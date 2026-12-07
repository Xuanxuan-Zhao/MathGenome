import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.CartierPicard
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CartierAndWeilDivisors
import Batteries.Tactic.OpenPrivate

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Order

universe u

namespace SchemeFoundations.CartierPicard

noncomputable section

open DivisorSpecs LineBundleSpecs
open private toAssociatedModule_isIso fractional_stalk_of_representative
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CartierAndWeilDivisors
open private isIso_sectionMap_iff isIso_of_locally_app germ_smul germ_restrict
  frameStalkEquiv from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles

variable {X : Scheme.{u}} [IsIntegral X]

private def fractionalModel (D : CartierDiv X) : X.Modules :=
  ⟨fractionalPresheaf D, CartierAndWeilDivisors.fractionalSheaf X D⟩

private def fractionalModelIso (D : CartierDiv X) : fractionalModel D ≅ associatedModule D := by
  exact (SheafOfModules.fullyFaithfulForget X.ringCatSheaf).preimageIso
    (@asIso _ _ _ _ (toAssociatedModule D) (toAssociatedModule_isIso D))

private lemma fractionalValue_smul {D : CartierDiv X} {U : X.Opens}
    (r : Γ(X, U)) (s : FractionalSection D U) (x : U) :
    fractionalValue (r • s) x = sectionInField x r * fractionalValue s x :=
  rfl

private lemma fractionalValue_res {D : CartierDiv X} {U V : X.Opens} (i : V ⟶ U)
    (s : FractionalSection D U) (x : V) :
    fractionalValue ((fractionalPresheaf D).map i.op s) x = fractionalValue s (i x) :=
  rfl

private lemma bijective_congr {A B : Type*} {f g : A → B} (h : Function.Bijective f)
    (e : ∀ x, f x = g x) : Function.Bijective g :=
  (funext e) ▸ h

omit [IsIntegral X] in
private lemma frame_bijective {M : X.Modules} {U V : X.Opens} (i : V ⟶ U)
    (s : Section M U) (h : IsIso (sectionMap s)) :
    Function.Bijective (fun r : Γ(X, V) ↦ r • restrictSection i s) :=
  (isIso_sectionMap_iff s).mp h V i.le

set_option backward.isDefEq.respectTransparency false in
private lemma fractionalFrame_bijective {D : CartierDiv X} {U V : X.Opens} (i : V ⟶ U)
    (s : FractionalSection D U)
    (h : IsIso (sectionMap (M := associatedModule D) ((toAssociatedModule D).app (op U) s))) :
    Function.Bijective (fun r : Γ(X, V) ↦ r • (show FractionalSection D V from (fractionalPresheaf D).map i.op s)) := by
  let e := (fractionalModelIso D).hom.app V
  have he := ConcreteCategory.bijective_of_isIso e
  apply (he.of_comp_iff' _).mp
  have hb := frame_bijective i _ h
  refine bijective_congr hb fun r ↦ ?_
  change r • (associatedModule D).presheaf.map i.op ((toAssociatedModule D).app (op U) s) =
    e (r • (show FractionalSection D V from (fractionalPresheaf D).map i.op s))
  exact (congrArg (fun v : Section (associatedModule D) V ↦ r • v)
    (PresheafOfModules.naturality_apply (toAssociatedModule D) i.op s).symm).trans
    ((fractionalModelIso D).hom.app_smul r _).symm

private lemma exists_unit_smul {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]
    (s t : A) (hs : Function.Bijective (fun r : R ↦ r • s))
    (ht : Function.Bijective (fun r : R ↦ r • t)) : ∃ a : Rˣ, (a : R) • t = s := by
  obtain ⟨a, ha⟩ := ht.surjective s
  obtain ⟨b, hb⟩ := hs.surjective t
  change a • t = s at ha
  change b • s = t at hb
  have hab : a * b = 1 := hs.injective (by
    rw [mul_smul, hb, ha, one_smul])
  exact ⟨⟨a, b, hab, (mul_comm b a).trans hab⟩, ha⟩

private def globalSectionHom {M : X.Modules} (s : Section M ⊤) : unit X ⟶ M :=
  (SheafOfModules.unitHomEquiv M).symm (globalSectionFamily M s)

omit [IsIntegral X] in
private lemma globalSectionHom_app {M : X.Modules} (s : Section M ⊤) (U : X.Opens)
    (r : Γ(X, U)) :
    (globalSectionHom s).app U r = r • restrictSection (homOfLE le_top) s :=
  rfl

set_option backward.isDefEq.respectTransparency false in
omit [IsIntegral X] in
private lemma of_unitHom_app {M : X.Modules} (f : unit X ⟶ M) (U : X.Opens) (r : Γ(X, U)) :
    f.app U r = r • restrictSection (homOfLE le_top) (f.app ⊤ (1 : Γ(X, ⊤))) := by
  let t := (SheafOfModules.unitHomEquiv M) f
  have h : restrictSection (homOfLE le_top) (f.app ⊤ (1 : Γ(X, ⊤))) =
      f.app U (1 : Γ(X, U)) := t.property (homOfLE le_top : U ⟶ ⊤).op
  calc
    f.app U r = r • f.app U (1 : Γ(X, U)) := by
      exact (congrArg (f.app U) (mul_one r).symm).trans (f.app_smul r _)
    _ = _ := congrArg (fun v : Section M U ↦ r • v) h.symm

private lemma principal_hasEquation (f : X.functionFieldˣ) (U : X.Opens) :
    HasEquation (principalCartierHom X (Additive.ofMul f)) U f := fun _ ↦ rfl

/-- A global equation trivializes its Cartier module. -/
theorem principalIso (f : X.functionFieldˣ) :
    Nonempty (unit X ≅ associatedModule (principalCartierHom X (Additive.ofMul f))) := by
  obtain ⟨s, -, hs⟩ := CartierAndWeilDivisors.fractionalFrame X _ ⊤ f (principal_hasEquation f ⊤)
  let t : Section (associatedModule (principalCartierHom X (Additive.ofMul f))) ⊤ :=
    (toAssociatedModule _).app (op (⊤ : X.Opens)) s
  let φ := globalSectionHom t
  have : IsIso φ := by
    rw [Scheme.Modules.Hom.isIso_iff_isIso_app]
    intro V
    apply (ConcreteCategory.isIso_iff_bijective (φ.app V)).mpr
    exact bijective_congr (frame_bijective (homOfLE le_top) t hs)
      (fun r ↦ (globalSectionHom_app t V r).symm)
  exact ⟨asIso φ⟩

private lemma locallyConstant_fraction {U : X.Opens}
    (a : U → X.functionField) (ha : IsLocallyConstant a) (x y : U) : a x = a y :=
  ha.apply_eq_of_isPreconnected
    (U.isOpen.isOpenEmbedding_subtypeVal.preirreducibleSpace.isPreirreducible_univ.isPreconnected)
    (Set.mem_univ x) (Set.mem_univ y)

private lemma generic_mem {U : X.Opens} (x : U) : genericPoint X ∈ U :=
  ((genericPoint_spec X).mem_open_set_iff U.isOpen).mpr ⟨x.1, Set.mem_univ _, x.2⟩

set_option backward.isDefEq.respectTransparency false in
private lemma principal_of_trivial (D : CartierDiv X) (e : unit X ≅ associatedModule D) :
    D ∈ (principalCartierHom X).range := by
  let d := e ≪≫ (fractionalModelIso D).symm
  let s : FractionalSection D ⊤ := d.hom.app ⊤ (1 : Γ(X, ⊤))
  let η : (⊤ : X.Opens) := ⟨genericPoint X, trivial⟩
  have hlocal (x : X) : ∃ (f : X.functionFieldˣ) (a : (X.presheaf.stalk x)ˣ),
      D.toMul.val ⟨x, trivial⟩ = equationClass x f ∧
      fractionalValue s η = (↑f⁻¹ : X.functionField) *
        algebraMap (X.presheaf.stalk x) X.functionField a := by
    obtain ⟨U, hx, f, hf⟩ := CartierAndWeilDivisors.exists_equation D x
    obtain ⟨t, ht, hframe⟩ := CartierAndWeilDivisors.fractionalFrame X D U f hf
    let i : U ⟶ ⊤ := homOfLE le_top
    let sU : FractionalSection D U := (fractionalPresheaf D).map i.op s
    have hsU : Function.Bijective (fun r : Γ(X, U) ↦ r • sU) :=
      bijective_congr (ConcreteCategory.bijective_of_isIso (d.hom.app U))
        (of_unitHom_app d.hom U)
    have htU : Function.Bijective (fun r : Γ(X, U) ↦ r • t) := by
      apply bijective_congr (fractionalFrame_bijective (𝟙 U) t hframe)
      intro r
      rfl
    obtain ⟨a, ha⟩ := exists_unit_smul sU t hsU htU
    let y : U := ⟨x, hx⟩
    refine ⟨f, Units.map (X.presheaf.germ U x hx).hom.toMonoidHom a, hf y, ?_⟩
    calc
      fractionalValue s η = fractionalValue s (i y) :=
        locallyConstant_fraction _ s.val.property _ _
      _ = fractionalValue sU y := (fractionalValue_res i s y).symm
      _ = sectionInField y a * (↑f⁻¹ : X.functionField) := by
        rw [← ha, fractionalValue_smul, ht]
      _ = _ := mul_comm _ _
  obtain ⟨f, a, -, ha⟩ := hlocal (genericPoint X)
  have hn : fractionalValue s η ≠ 0 := ha ▸ mul_ne_zero (f⁻¹).ne_zero (a.isUnit.map _).ne_zero
  let g := Units.mk0 (fractionalValue s η) hn
  refine ⟨Additive.ofMul g⁻¹, ?_⟩
  apply congrArg Additive.ofMul
  apply Subtype.ext
  funext x
  change equationClass x.1 g⁻¹ = D.toMul.val x
  obtain ⟨f, a, hf, ha⟩ := hlocal x.1
  rw [show D.toMul.val x = equationClass x.1 f from hf]
  apply (QuotientGroup.mk'_eq_mk' (N := localUnits X x.1)).mpr
  let b := Units.map (algebraMap (X.presheaf.stalk x.1) X.functionField).toMonoidHom a
  refine ⟨b, ⟨a, rfl⟩, ?_⟩
  have hg : g = f⁻¹ * b := Units.ext ha
  rw [hg, mul_inv_rev, inv_inv, mul_assoc, mul_comm f b, ← mul_assoc, inv_mul_cancel, one_mul]

private structure FrameAt (M : X.Modules) (x : X) where
  opens : X.Opens
  mem_open : x ∈ opens
  generator : Section M opens
  isFrame : IsIso (sectionMap generator)

omit [IsIntegral X] in
private lemma frameExists {M : X.Modules} (h : IsLineBundle M) (x : X) :
    Nonempty (FrameAt M x) := by
  obtain ⟨U, hx, ⟨e⟩⟩ := h x
  obtain ⟨s, hs⟩ := (LineBundles.sectionsAsMaps X M U).surjective e.inv
  exact ⟨⟨U, hx, s, hs.symm ▸ e.isIso_inv⟩⟩

private abbrev GenericCoordinates (M : X.Modules) :=
  ModuleStalk M (genericPoint X) ≃ₗ[X.functionField] X.functionField

private def genericValue {M : X.Modules} (e : GenericCoordinates M)
    {U : X.Opens} (s : Section M U) (x : U) : X.functionField :=
  e (germ (genericPoint X) (generic_mem x) s)

private lemma genericValue_res {M : X.Modules} (e : GenericCoordinates M)
    {U V : X.Opens} (i : V ⟶ U) (s : Section M U) (y : V) :
    genericValue e (restrictSection i s) y = genericValue e s (i y) :=
  congrArg e (germ_restrict s i (genericPoint X) (generic_mem y))

private lemma genericValue_smul {M : X.Modules} (e : GenericCoordinates M)
    {U : X.Opens} (r : Γ(X, U)) (s : Section M U) (x : U) :
    genericValue e (r • s) x = sectionInField x r * genericValue e s x := by
  let : Nonempty U := ⟨x⟩
  unfold genericValue
  rw [germ_smul, map_smul]
  exact congrArg (fun z : X.functionField ↦ z * e (germ (genericPoint X) (generic_mem x) s))
    (X.algebraMap_germ_eq_germToFunctionField x.2 r).symm

private def frameValueUnit {M : X.Modules} (e : GenericCoordinates M)
    {U : X.Opens} (t : Section M U) (ht : IsIso (sectionMap t)) (x : U) : X.functionFieldˣ :=
  Units.mk0 (genericValue e t x) (by
    intro h
    have hz : germ (genericPoint X) (generic_mem x) t = 0 :=
      e.injective (h.trans (map_zero e).symm)
    let d := frameStalkEquiv t ht (genericPoint X) (generic_mem x)
    have hd : d 1 = d 0 := by
      change (1 : X.functionField) • germ (genericPoint X) (generic_mem x) t =
        (0 : X.functionField) • germ (genericPoint X) (generic_mem x) t
      rw [hz, smul_zero, smul_zero]
    exact one_ne_zero (d.injective hd))

set_option backward.isDefEq.respectTransparency false in
private lemma frame_equations_agree {M : X.Modules} (e : GenericCoordinates M)
    {U V : X.Opens} (s : Section M U) (t : Section M V)
    (hs : IsIso (sectionMap s)) (ht : IsIso (sectionMap t))
    (x : U) (y : V) (z : (U ⊓ V : X.Opens)) :
    equationClass z.1 (frameValueUnit e s hs x)⁻¹ =
      equationClass z.1 (frameValueUnit e t ht y)⁻¹ := by
  let i : U ⊓ V ⟶ U := homOfLE inf_le_left
  let j : U ⊓ V ⟶ V := homOfLE inf_le_right
  obtain ⟨a, ha⟩ := exists_unit_smul _ _ (frame_bijective i s hs) (frame_bijective j t ht)
  let b := Units.map (algebraMap (X.presheaf.stalk z.1) X.functionField).toMonoidHom
    (Units.map (X.presheaf.germ (U ⊓ V) z.1 z.2).hom.toMonoidHom a)
  have h : frameValueUnit e s hs x = b * frameValueUnit e t ht y := by
    apply Units.ext
    change genericValue e s (i z) = sectionInField z a * genericValue e t (j z)
    rw [← genericValue_res e i, ← genericValue_res e j, ← ha, genericValue_smul]
  apply (QuotientGroup.mk'_eq_mk' (N := localUnits X z.1)).mpr
  exact ⟨b, ⟨_, rfl⟩, by rw [h, mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]⟩

private def divisorFromFrames {M : X.Modules} (e : GenericCoordinates M)
    (F : ∀ x : X, FrameAt M x) : CartierDiv X :=
  Additive.ofMul ⟨fun x ↦ equationClass x.1
    (frameValueUnit e (F x.1).generator (F x.1).isFrame ⟨x.1, (F x.1).mem_open⟩)⁻¹,
    fun x ↦ ⟨(F x.1).opens, (F x.1).mem_open, homOfLE le_top,
      (frameValueUnit e (F x.1).generator (F x.1).isFrame ⟨x.1, (F x.1).mem_open⟩)⁻¹,
      fun y ↦ frame_equations_agree e (F y.1).generator (F x.1).generator
        (F y.1).isFrame (F x.1).isFrame ⟨y.1, (F y.1).mem_open⟩ ⟨x.1, (F x.1).mem_open⟩
        ⟨y.1, ⟨(F y.1).mem_open, y.2⟩⟩⟩⟩

private lemma divisorFromFrames_equation {M : X.Modules} (e : GenericCoordinates M)
    (F : ∀ x : X, FrameAt M x) (x : X) :
    HasEquation (divisorFromFrames e F) (F x).opens
      (frameValueUnit e (F x).generator (F x).isFrame ⟨x, (F x).mem_open⟩)⁻¹ :=
  fun y ↦ frame_equations_agree e (F y.1).generator (F x).generator (F y.1).isFrame (F x).isFrame
    ⟨y.1, (F y.1).mem_open⟩ ⟨x, (F x).mem_open⟩ ⟨y.1, ⟨(F y.1).mem_open, y.2⟩⟩

set_option backward.isDefEq.respectTransparency false in
private lemma genericValue_mem_fractional {M : X.Modules}
    (e : GenericCoordinates M) (F : ∀ x : X, FrameAt M x)
    {U : X.Opens} (s : Section M U) (x : U) :
    InFractionalStalk (divisorFromFrames e F) x.1 (genericValue e s x) := by
  let B := F x.1
  let W := U ⊓ B.opens
  let i : W ⟶ U := homOfLE inf_le_left
  let j : W ⟶ B.opens := homOfLE inf_le_right
  let y : W := ⟨x.1, ⟨x.2, B.mem_open⟩⟩
  let f := (frameValueUnit e B.generator B.isFrame ⟨x.1, B.mem_open⟩)⁻¹
  obtain ⟨r, hr⟩ := (frame_bijective j B.generator B.isFrame).surjective (restrictSection i s)
  have he : genericValue e s x = (↑f⁻¹ : X.functionField) * sectionInField y r := by
    change genericValue e s (i y) = _
    rw [← genericValue_res e i, ← hr, genericValue_smul, genericValue_res, mul_comm]
    simp only [f, inv_inv]
    rfl
  rw [he]
  exact fractional_stalk_of_representative _ _ f rfl (X.presheaf.germ W x.1 y.2 r)

private def genericFractionalSection {M : X.Modules} (e : GenericCoordinates M)
    (F : ∀ x : X, FrameAt M x) {U : X.Opens} (s : Section M U) :
    FractionalSection (divisorFromFrames e F) U :=
  ⟨⟨genericValue e s, IsLocallyConstant.of_constant _ (fun _ _ ↦ rfl)⟩,
    genericValue_mem_fractional e F s⟩

set_option backward.isDefEq.respectTransparency false in
private def genericFractionalLinear {M : X.Modules} (e : GenericCoordinates M)
    (F : ∀ x : X, FrameAt M x) (U : X.Opensᵒᵖ) :
    M.val.obj U →ₗ[X.ringCatSheaf.obj.obj U] FractionalSection (divisorFromFrames e F) U.unop where
  toFun := genericFractionalSection e F
  map_add' s t := by
    apply Subtype.ext (Subtype.ext (funext fun x ↦ ?_))
    change e (M.presheaf.germ _ _ (generic_mem x) (s + t)) =
      e (M.presheaf.germ _ _ (generic_mem x) s) + e (M.presheaf.germ _ _ (generic_mem x) t)
    rw [map_add, map_add]
  map_smul' r s := Subtype.ext (Subtype.ext (funext fun x ↦ genericValue_smul e r s x))

set_option backward.isDefEq.respectTransparency false in
private def genericFractionalHom {M : X.Modules} (e : GenericCoordinates M)
    (F : ∀ x : X, FrameAt M x) : M ⟶ fractionalModel (divisorFromFrames e F) := by
  refine ⟨?_⟩
  refine { app := fun U ↦ ModuleCat.ofHom (genericFractionalLinear e F U), naturality := ?_ }
  intro U V i
  apply ModuleCat.hom_ext (LinearMap.ext fun s ↦ ?_)
  exact Subtype.ext (Subtype.ext (funext fun x ↦ genericValue_res e i.unop s x))

set_option backward.isDefEq.respectTransparency false in
private lemma genericFractionalHom_isIso {M : X.Modules} (e : GenericCoordinates M)
    (F : ∀ x : X, FrameAt M x) : IsIso (genericFractionalHom e F) := by
  let φ := genericFractionalHom e F
  let D := divisorFromFrames e F
  apply isIso_of_locally_app
  intro x
  let B := F x
  let f := (frameValueUnit e B.generator B.isFrame ⟨x, B.mem_open⟩)⁻¹
  obtain ⟨s, hs, hframe⟩ :=
    CartierAndWeilDivisors.fractionalFrame X D B.opens f (divisorFromFrames_equation e F x)
  refine ⟨B.opens, B.mem_open, fun V hV ↦ ?_⟩
  let i : V ⟶ B.opens := homOfLE hV
  have h : φ.app V (restrictSection i B.generator) = (fractionalPresheaf D).map i.op s := by
    apply Subtype.ext
    apply Subtype.ext
    funext y
    change genericValue e (restrictSection i B.generator) y = fractionalValue s (i y)
    rw [genericValue_res, hs]
    simp only [f, inv_inv]
    rfl
  apply (ConcreteCategory.isIso_iff_bijective (φ.app V)).mpr
  apply (Function.Bijective.of_comp_iff (φ.app V) (frame_bijective i B.generator B.isFrame)).mp
  exact bijective_congr (fractionalFrame_bijective i s hframe) fun r ↦ by
    change r • (show FractionalSection D V from (fractionalPresheaf D).map i.op s) = φ.app V (r • restrictSection i B.generator)
    rw [φ.app_smul, h]

/-- Choose generic coordinates for the line bundle and use the inverse values of local
frames as the Cartier equations. -/
theorem representsLineBundles : CartierPicardSpecs.RepresentsLineBundles.{u} := by
  intro X _ L
  let F : ∀ x : X, FrameAt L.val x := fun x ↦ Classical.choice (frameExists L.property x)
  let B := F (genericPoint X)
  let e : GenericCoordinates L.val :=
    (frameStalkEquiv B.generator B.isFrame (genericPoint X) B.mem_open).symm
  let D := divisorFromFrames e F
  let φ := genericFractionalHom e F
  let : IsIso φ := genericFractionalHom_isIso e F
  exact ⟨D, ⟨(fractionalModelIso D).symm ≪≫ (asIso φ).symm⟩⟩

private def divisorLineBundle (D : CartierDiv X) : LineBundle X :=
  ⟨associatedModule D, CartierAndWeilDivisors.associatedLine X D⟩

/-- The homomorphism assigning to a Cartier divisor its associated line bundle class. -/
def toPic (X : Scheme.{u}) [IsIntegral X] : CartierDiv X →+ Additive (Pic X) where
  toFun D := Additive.ofMul (picClass (divisorLineBundle D))
  map_zero' := by
    obtain ⟨e⟩ := principalIso (1 : X.functionFieldˣ)
    have hzero : principalCartierHom X (Additive.ofMul 1) = 0 :=
      (principalCartierHom X).map_zero
    rw [hzero] at e
    exact congrArg Additive.ofMul (Quotient.sound (s := lineBundleIso X) ⟨e.symm⟩)
  map_add' D E := by
    obtain ⟨e, -⟩ := CartierAndWeilDivisors.associatedTensor X D E
    exact congrArg Additive.ofMul (Quotient.sound (s := lineBundleIso X) ⟨e.symm⟩)

@[simp]
theorem toPic_apply (D : CartierDiv X) (h : IsLineBundle (associatedModule D)) :
    toPic X D = Additive.ofMul (picClass ⟨associatedModule D, h⟩) :=
  rfl

theorem toPic_ker (X : Scheme.{u}) [IsIntegral X] :
    (toPic X).ker = (principalCartierHom X).range := by
  ext D
  rw [AddMonoidHom.mem_ker, AddMonoidHom.mem_range]
  constructor
  · intro h
    have hclass : picClass (divisorLineBundle D) = picClass (LineBundles.trivialLineBundle X) := h
    obtain ⟨e⟩ := Quotient.exact hclass
    exact principal_of_trivial D e.symm
  · rintro ⟨f, rfl⟩
    obtain ⟨e⟩ := principalIso (Additive.toMul f)
    exact congrArg Additive.ofMul (Quotient.sound (s := lineBundleIso X) ⟨e.symm⟩)

theorem toPic_surjective (X : Scheme.{u}) [IsIntegral X] : Function.Surjective (toPic X) := by
  intro L
  refine Quotient.inductionOn L fun A ↦ ?_
  obtain ⟨D, ⟨e⟩⟩ := representsLineBundles X A
  exact ⟨D, congrArg Additive.ofMul (Quotient.sound (s := lineBundleIso X) ⟨e⟩)⟩

open CartierPicardSpecs (CartierClassGroup)

private lemma principal_normal (X : Scheme.{u}) [IsIntegral X] :
    (principalCartierHom X).range.Normal := by
  constructor
  intro n hn g
  rwa [add_comm g n, add_assoc, add_neg_cancel, add_zero]

set_option backward.isDefEq.respectTransparency false in
/-- The Cartier divisor class group is the Picard group. -/
def classGroupIso (X : Scheme.{u}) [IsIntegral X] :
    CartierClassGroup X ≃+ Additive (Pic X) := by
  letI := principal_normal X
  exact (QuotientAddGroup.quotientAddEquivOfEq (toPic_ker X).symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective (toPic X) (toPic_surjective X))

set_option backward.isDefEq.respectTransparency false in
@[simp]
theorem classGroupIso_mk (D : CartierDiv X) :
    classGroupIso X (QuotientAddGroup.mk (s := (principalCartierHom X).range) D) = toPic X D := by
  let := principal_normal X
  unfold classGroupIso
  rw [AddEquiv.trans_apply, QuotientAddGroup.quotientAddEquivOfEq_mk]
  exact QuotientAddGroup.kerLift_mk (toPic X) D

theorem comparison : CartierPicardSpecs.Comparison.{u} := by
  intro X _
  exact ⟨LineBundles.picCommGroup X, fun _ ↦ rfl, fun _ _ _ ↦ rfl,
    toPic X, fun D h ↦ toPic_apply D h, toPic_ker X, toPic_surjective X,
    classGroupIso X, fun D ↦ classGroupIso_mk D⟩

end

end SchemeFoundations.CartierPicard
