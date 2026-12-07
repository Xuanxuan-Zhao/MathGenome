import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.CartierAndWeilDivisors
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles
import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
import Batteries.Tactic.OpenPrivate

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Order
open SchemeFoundations.DivisorSpecs
open private isIso_sectionMap_iff isIso_of_locally_app from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles

universe u

namespace SchemeFoundations.CartierAndWeilDivisors

noncomputable section

abbrev cartierDiv := DivisorSpecs.CartierDiv
abbrev cartierSheaf := DivisorSpecs.cartierSheaf
abbrev hasEquation := @DivisorSpecs.HasEquation
abbrev principalCartierHom := DivisorSpecs.principalCartierHom
abbrev effectiveCartier := DivisorSpecs.EffectiveCartier
abbrev isEffectiveCartier := @DivisorSpecs.IsEffectiveCartier
abbrev associatedModule := @DivisorSpecs.associatedModule
abbrev rationalFunctionModule := DivisorSpecs.rationalFunctionModule
abbrev associatedInclusion := @DivisorSpecs.associatedInclusion
abbrev functionFieldPullback := @DivisorSpecs.functionFieldPullback
abbrev weilDiv := DivisorSpecs.WeilDiv
abbrev weilClassGroup := DivisorSpecs.WeilClassGroup
abbrev principalWeilSubgroup := DivisorSpecs.PrincipalWeil
abbrev weilCoefficient := @DivisorSpecs.weilCoefficient

variable {X Y : Scheme.{u}}

theorem exists_equation [IsIntegral X] (D : CartierDiv X) (x : X) :
    ∃ U : X.Opens, x ∈ U ∧ ∃ f : X.functionFieldˣ, HasEquation D U f := by
  obtain ⟨U, hx, _, f, hf⟩ := D.toMul.property ⟨x, trivial⟩
  exact ⟨U, hx, f, hf⟩

private lemma finite_height_one_nonunits [IsIntegral X] [IsLocallyNoetherian X]
    {U : X.Opens} (hU : IsAffineOpen U) [Nonempty U] (a : Γ(X, U)) (ha : a ≠ 0) :
    {y : X | ∃ hy : y ∈ U, coheight y = 1 ∧
      ¬ IsUnit (X.presheaf.germ U y hy a)}.Finite := by
  have : IsNoetherianRing Γ(X, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  have : IsDomain Γ(X, U) := IsIntegral.component_integral U
  let I : Ideal Γ(X, U) := Ideal.span {a}
  have hi : Function.Injective (PrimeSpectrum.asIdeal (R := Γ(X, U))) :=
    fun _ _ h ↦ PrimeSpectrum.ext h
  have hf := (I.finite_minimalPrimes_of_isNoetherianRing.preimage hi.injOn).image hU.fromSpec
  apply hf.subset
  rintro y ⟨hy, hy₁, hy₂⟩
  let z : U := ⟨y, hy⟩
  refine ⟨hU.primeIdealOf z, ?_, hU.fromSpec_primeIdealOf z⟩
  have hp : (hU.primeIdealOf z).asIdeal.height = 1 := by
    rw [idealHeight_eq_coheight Γ(X, U) (hU.primeIdealOf z)]
    change coheight (hU.isoSpec.hom z) = 1
    exact (coheight_eq_of_isOpenImmersion (x := (show U.toScheme from z)) hU.isoSpec.hom).trans
      ((coheight_eq_of_isOpenImmersion (x := (show U.toScheme from z)) U.ι).symm.trans hy₁)
  have ham : a ∈ (hU.primeIdealOf z).asIdeal := by
    rw [hU.primeIdealOf_eq_map_closedPoint]
    exact hy₂
  have : (hU.primeIdealOf z).asIdeal.FiniteHeight := ⟨Or.inr (by rw [hp]; simp)⟩
  exact Ideal.mem_minimalPrimes_of_height_le (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ham))
    (hp ▸ Ideal.one_le_height_span_singleton_of_mem_nonZeroDivisors
      (mem_nonZeroDivisors_of_ne_zero ha))

theorem principalWeilLocallyFinite : PrincipalWeilLocallyFinite.{u} := by
  intro X _ _ f x
  obtain ⟨_, ⟨U, hU, rfl⟩, hx, _⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  let : Nonempty U := ⟨⟨x, hx⟩⟩
  let : IsDomain Γ(X, U) := IsIntegral.component_integral U
  let := functionField_isFractionRing_of_isAffineOpen X U hU
  obtain ⟨a, b, hb, h⟩ := IsFractionRing.div_surjective Γ(X, U) f.val
  change X.germToFunctionField U a / X.germToFunctionField U b = f.val at h
  have ha : a ≠ 0 := by
    intro ha
    rw [ha, map_zero, zero_div] at h
    exact f.ne_zero h.symm
  have hb' : b ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hb
  refine ⟨U, U.isOpen.mem_nhds hx, ?_⟩
  refine ((finite_height_one_nonunits hU a ha).union
    (finite_height_one_nonunits hU b hb')).subset ?_
  rintro y ⟨hy, hn⟩
  have hy₁ : coheight y = 1 := by
    by_contra hc
    exact hn (Scheme.ord_eq_zero_of_coheight_neq_one hc _)
  by_cases hau : IsUnit (X.presheaf.germ U y hy a)
  · by_cases hbu : IsUnit (X.presheaf.germ U y hy b)
    · exfalso
      have hbK : X.germToFunctionField U b ≠ 0 := fun he ↦
        hb' (X.germToFunctionField_injective U (he.trans (map_zero _).symm))
      have hmul := (div_eq_iff hbK).mp h
      have horder := Scheme.ord_mul (x := y) f.ne_zero hbK
      rw [← hmul] at horder
      have hzero (c : Γ(X, U)) (hc : IsUnit (X.presheaf.germ U y hy c)) :
          Scheme.ord (X.germToFunctionField U c) y = 0 := by
        have := krullDimLE_of_coheight_le hy₁.le
        rw [Scheme.ord_eq_iff hy₁]
        · rw [← X.algebraMap_germ_eq_germToFunctionField hy c]
          exact Ring.ordFrac_of_isUnit hc
        · rw [← X.algebraMap_germ_eq_germToFunctionField hy c]
          exact (hc.map (algebraMap (X.presheaf.stalk y) X.functionField)).ne_zero
      rw [hzero a hau, hzero b hbu, add_zero] at horder
      exact hn horder.symm
    · exact Or.inr ⟨hy, hy₁, hbu⟩
  · exact Or.inl ⟨hy, hy₁, hau⟩

/-- The principal Weil divisor with coefficients given by the length-difference order. -/
def principalWeil (X : Scheme.{u}) [IsIntegral X] [IsLocallyNoetherian X] :
    Additive X.functionFieldˣ →+ WeilDiv X :=
  principalWeilOf X (principalWeilLocallyFinite X)

@[simp]
theorem principalWeil_apply [IsIntegral X] [IsLocallyNoetherian X]
    (f : X.functionFieldˣ) (x : X) :
    DivisorSpecs.weilCoefficient (principalWeil X (Additive.ofMul f)) x = Scheme.ord f.val x :=
  rfl

theorem principalWeilComparison : PrincipalWeilComparison.{u} := by
  intro X _ _
  refine ⟨principalWeil X, fun _ _ ↦ rfl, ?_⟩
  ext D
  constructor
  · rintro ⟨f, rfl⟩
    exact ⟨f.toMul, fun _ ↦ rfl⟩
  · rintro ⟨f, hf⟩
    refine ⟨Additive.ofMul f, Subtype.ext ?_⟩
    ext x
    exact (hf x).symm

theorem normalizedOrder : NormalizedOrder.{u} := by
  intro X _ _ x _ hx a
  let : Ring.KrullDimLE 1 (X.presheaf.stalk x) := krullDimLE_of_coheight_le hx.le
  exact Ring.ordFrac_eq_valuation_inv (R := X.presheaf.stalk x) a

private def fractionalPredicate [IsIntegral X] (D : CartierDiv X) :
    TopCat.LocalPredicate (fun _ : X.carrier ↦ X.functionField) where
  pred {U} a := IsLocallyConstant a ∧ ∀ x : U, InFractionalStalk D x.1 (a x)
  res {_ _} i _ h := ⟨h.1.comp_continuous (Opens.isOpenEmbedding_of_le i.le).continuous,
    fun x ↦ h.2 (i x)⟩
  locality {U} a h := by
    refine ⟨fun s ↦ ?_, fun x ↦ ?_⟩
    · apply isOpen_iff_forall_mem_open.mpr
      intro x hx
      obtain ⟨V, hxV, i, hV⟩ := h x
      let j : V → U := i
      let O : Set V := (a ∘ j) ⁻¹' s
      have hO : IsOpen O := hV.1 s
      refine ⟨j '' O, ?_, (Opens.isOpenEmbedding_of_le i.le).isOpenMap O hO, ?_⟩
      · rintro _ ⟨y, hy, rfl⟩
        exact hy
      · exact ⟨⟨x.1, hxV⟩, hx, rfl⟩
    · obtain ⟨V, hxV, i, hV⟩ := h x
      exact hV.2 ⟨x.1, hxV⟩

theorem fractionalSheaf : FractionalSheaf.{u} := by
  intro X _ D
  apply (TopCat.Presheaf.isSheaf_iff_isSheaf_comp' (CategoryTheory.forget Ab) _).mpr
  apply TopCat.Presheaf.isSheaf_of_iso (F := TopCat.subpresheafToTypes
    (fractionalPredicate D).toPrelocalPredicate)
  · refine NatIso.ofComponents (fun U ↦ Equiv.toIso ?_) ?_
    · exact
        { toFun := fun s ↦ ⟨⟨s.val, s.property.1⟩, s.property.2⟩
          invFun := fun s ↦ ⟨s.val.val, s.val.property, s.property⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
    · intros
      rfl
  · exact TopCat.subpresheafToTypes.isSheaf (fractionalPredicate D)

private lemma fractional_stalk_of_representative [IsIntegral X] (D : CartierDiv X) (x : X)
    (f : X.functionFieldˣ) (hf : equationClass x f = D.toMul.val ⟨x, trivial⟩)
    (r : X.presheaf.stalk x) :
    InFractionalStalk D x ((↑f⁻¹ : X.functionField) *
      algebraMap (X.presheaf.stalk x) X.functionField r) := by
  intro g hg
  obtain ⟨z, hz, hz'⟩ :=
    (QuotientGroup.mk'_eq_mk' (N := localUnits X x)).mp (hf.trans hg.symm)
  obtain ⟨u, rfl⟩ := hz
  refine ⟨(u : X.presheaf.stalk x) * r, ?_⟩
  rw [← hz', map_mul, mul_inv_rev, Units.val_mul]
  simp only [Units.val_inv_eq_inv_val, Units.coe_map, RingHom.toMonoidHom_eq_coe,
    MonoidHom.coe_ofClass]
  have hu : algebraMap (X.presheaf.stalk x) X.functionField ↑u ≠ 0 :=
    (u.isUnit.map _).ne_zero
  field_simp

private def fractionalFrameSection [IsIntegral X] (D : CartierDiv X) (U : X.Opens)
    (f : X.functionFieldˣ) (hf : HasEquation D U f) : FractionalSection D U :=
  ⟨⟨fun _ ↦ (↑f⁻¹ : X.functionField), IsLocallyConstant.const _⟩,
    fun x ↦ by
      simpa only [map_one, mul_one] using
        fractional_stalk_of_representative D x.1 f (hf x).symm 1⟩

private lemma fieldValue_injective [IsIntegral X] {U : X.Opens} (x : U) :
    Function.Injective (sectionInField x) :=
  (IsFractionRing.injective (X.presheaf.stalk x.1) X.functionField).comp
    (germ_injective_of_isIntegral X x.1 x.2)

private lemma fieldValue_res [IsIntegral X] {U V : X.Opens} (i : V ⟶ U) (x : V) (r : Γ(X, U)) :
    sectionInField x (X.presheaf.map i.op r) = sectionInField (i x) r :=
  congrArg (algebraMap (X.presheaf.stalk x.1) X.functionField)
    (X.presheaf.germ_res_apply i x.1 x.2 r)

set_option backward.isDefEq.respectTransparency false in
private theorem section_of_local_fields [IsIntegral X] {U : X.Opens}
    (a : U → X.functionField) (ha : IsLocallyConstant a)
    (h : ∀ x : U, ∃ r : X.presheaf.stalk x.1,
      algebraMap (X.presheaf.stalk x.1) X.functionField r = a x) :
    ∃ r : Γ(X, U), ∀ x : U, sectionInField x r = a x := by
  classical
  have hlocal (x : U) : ∃ (V : X.Opens) (i : V ⟶ U) (_ : x.1 ∈ V) (r : Γ(X, V)),
      ∀ y : V, sectionInField y r = a (i y) := by
    obtain ⟨z, hz⟩ := h x
    obtain ⟨W, hx, w, hw⟩ := X.presheaf.exists_germ_eq z
    let V := U ⊓ W
    let i : V ⟶ U := homOfLE inf_le_left
    let j : V ⟶ W := homOfLE inf_le_right
    refine ⟨V, i, ⟨x.2, hx⟩, X.presheaf.map j.op w, fun y ↦ ?_⟩
    have hpre : PreirreducibleSpace U := U.isOpen.isOpenEmbedding_subtypeVal.preirreducibleSpace
    have ea : a (i y) = a x := ha.apply_eq_of_isPreconnected
      hpre.isPreirreducible_univ.isPreconnected (Set.mem_univ (i y)) (Set.mem_univ x)
    rw [fieldValue_res, sectionInField_eq (j y) ⟨x.1, hx⟩, ea]
    exact (congrArg (algebraMap _ X.functionField) hw).trans hz
  choose V i hx r hr using hlocal
  have hcover : U ≤ iSup V := fun x hxu ↦ Opens.mem_iSup.mpr ⟨⟨x, hxu⟩, hx ⟨x, hxu⟩⟩
  have hcompat : TopCat.Presheaf.IsCompatible X.presheaf V r := by
    intro x y
    by_cases hne : Nonempty (V x ⊓ V y : X.Opens)
    · let z := hne.some
      apply fieldValue_injective z
      erw [fieldValue_res, fieldValue_res, hr, hr]
      rfl
    · have he : V x ⊓ V y = ⊥ := SetLike.ext' (Set.not_nonempty_iff_eq_empty.mp
        (fun h ↦ hne h.to_subtype))
      let : Subsingleton Γ(X, V x ⊓ V y) :=
        CommRingCat.subsingleton_of_isTerminal (X.sheaf.isTerminalOfEqEmpty he)
      exact Subsingleton.elim _ _
  obtain ⟨t, ht, _⟩ := X.sheaf.existsUnique_gluing' V U i hcover r hcompat
  refine ⟨t, fun x ↦ ?_⟩
  let y : V x := ⟨x.1, hx x⟩
  exact (fieldValue_res (i x) y t).symm.trans
    ((congrArg (sectionInField y) (ht x)).trans (hr x y))

private instance toAssociatedModule_isIso [IsIntegral X] (D : CartierDiv X) :
    IsIso (toAssociatedModule D) := by
  let M : X.Modules := ⟨fractionalPresheaf D, fractionalSheaf X D⟩
  let φ : M ⟶ DivisorSpecs.associatedModule D := ⟨toAssociatedModule D⟩
  have : IsIso ((Scheme.Modules.toPresheaf X).map φ) := by
    change IsIso (CategoryTheory.toSheafify _ (fractionalPresheaf D).presheaf)
    exact CategoryTheory.isIso_toSheafify _ (fractionalSheaf X D)
  have hφ : IsIso φ := isIso_of_reflects_iso φ (Scheme.Modules.toPresheaf X)
  let e := @asIso _ _ _ _ φ hφ
  exact ((SheafOfModules.forget X.ringCatSheaf).mapIso e).isIso_hom

set_option backward.isDefEq.respectTransparency false in
theorem fractionalFrame : FractionalFrame.{u} := by
  intro X _ D U f hf
  let s := fractionalFrameSection D U f hf
  refine ⟨s, fun _ ↦ rfl, (isIso_sectionMap_iff _).mpr ?_⟩
  intro W hW
  let e := (PresheafOfModules.evaluation X.ringCatSheaf.obj (op W)).map (toAssociatedModule D)
  have : IsIso e := Functor.map_isIso _ (toAssociatedModule D)
  have he := ConcreteCategory.bijective_of_isIso e
  let i : W ⟶ U := homOfLE hW
  let t : FractionalSection D W := (fractionalPresheaf D).map i.op s
  change Function.Bijective (fun r : Γ(X, W) ↦ r •
    (associatedModule D).presheaf.map i.op ((toAssociatedModule D).app (op U) s))
  have hcomm (r : Γ(X, W)) : e (r • t) =
      r • (associatedModule D).presheaf.map i.op ((toAssociatedModule D).app (op U) s) := by
    let r' : X.ringCatSheaf.obj.obj (op W) := r
    exact (e.hom.map_smul r' (show _ from t)).trans (congrArg (fun z ↦ r' • z)
      (PresheafOfModules.naturality_apply (toAssociatedModule D) i.op s))
  rw [← show (fun r : Γ(X, W) ↦ e (r • t)) = _ from funext hcomm]
  apply he.comp
  refine ⟨?_, ?_⟩
  · intro r r' h
    apply TopCat.Presheaf.section_ext X.sheaf W
    intro x hx
    have h' := congrArg (fun a : FractionalSection D W ↦ fractionalValue a ⟨x, hx⟩) h
    change sectionInField ⟨x, hx⟩ r * (↑f⁻¹ : X.functionField) =
      sectionInField ⟨x, hx⟩ r' * (↑f⁻¹ : X.functionField) at h'
    exact congrArg (X.presheaf.germ W x hx)
      (fieldValue_injective ⟨x, hx⟩ (mul_right_cancel₀ (f⁻¹).ne_zero h'))
  · intro b
    let a : W → X.functionField := fun x ↦ fractionalValue b x * (f : X.functionField)
    have ha : IsLocallyConstant a := b.val.property.comp (· * (f : X.functionField))
    obtain ⟨r, hr⟩ := section_of_local_fields a ha (fun x ↦ by
      obtain ⟨g, hg⟩ := b.property x f (hf (i x)).symm
      refine ⟨g, ?_⟩
      change _ = b.val.val x * (f : X.functionField)
      rw [hg, mul_comm (↑f⁻¹ : X.functionField), mul_assoc, Units.inv_mul, mul_one])
    refine ⟨r, Subtype.ext (Subtype.ext (funext fun x ↦ ?_))⟩
    change sectionInField x r * (↑f⁻¹ : X.functionField) = fractionalValue b x
    rw [hr]
    dsimp only [a]
    rw [mul_assoc, Units.mul_inv, mul_one]

theorem associatedInclusionMono : AssociatedInclusionMono.{u} := by
  intro X _ D
  change Mono ((PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).map
    (fractionalSubmodule D).ι)
  have hm : Mono (fractionalSubmodule D).ι :=
    PresheafOfModules.mono_of_injective (fun _ ↦ Subtype.val_injective)
  exact @Functor.map_mono _ _ _ _
    (PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)) inferInstance
    _ _ (fractionalSubmodule D).ι hm

theorem associatedLine : AssociatedLine.{u} := by
  intro X _ D x
  obtain ⟨U, hx, f, hf⟩ := exists_equation D x
  obtain ⟨s, -, hs⟩ := fractionalFrame X D U f hf
  exact ⟨U, hx, ⟨(@asIso _ _ _ _ (LineBundleSpecs.sectionMap _) hs).symm⟩⟩

private def equationOfSection [IsIntegral X] (U : X.Opens) [Nonempty U]
    (a : Γ(X, U)) (ha : a ≠ 0) : X.functionFieldˣ :=
  Units.mk0 (X.germToFunctionField U a)
    (fun h ↦ ha (X.germToFunctionField_injective U (h.trans (map_zero _).symm)))

private lemma effective_equations_agree [IsIntegral X] (I : X.IdealSheafData)
    (U V : X.affineOpens) [Nonempty U.1] [Nonempty V.1]
    (a : Γ(X, U.1)) (b : Γ(X, V.1)) (ha : a ≠ 0) (hb : b ≠ 0)
    (hU : I.ideal U = Ideal.span {a}) (hV : I.ideal V = Ideal.span {b})
    (x : X) (hxU : x ∈ U.1) (hxV : x ∈ V.1) :
    equationClass x (equationOfSection U.1 a ha) =
      equationClass x (equationOfSection V.1 b hb) := by
  obtain ⟨_, ⟨W, hW, rfl⟩, hx, hw⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open
      (show x ∈ (U.1 ⊓ V.1 : X.Opens) from ⟨hxU, hxV⟩) (U.1 ⊓ V.1).isOpen
  let A : X.affineOpens := ⟨W, hW⟩
  let i : W ⟶ U.1 := homOfLE (hw.trans inf_le_left)
  let j : W ⟶ V.1 := homOfLE (hw.trans inf_le_right)
  have h₁ := I.map_ideal' (U := A) (V := U) i.op
  have h₂ := I.map_ideal' (U := A) (V := V) j.op
  rw [hU, Ideal.map_span, Set.image_singleton] at h₁
  rw [hV, Ideal.map_span, Set.image_singleton] at h₂
  have hs := congrArg (Ideal.map (X.presheaf.germ W x hx).hom) (h₁.trans h₂.symm)
  simp only [Ideal.map_span, Set.image_singleton] at hs
  have hG : Ideal.span {X.presheaf.germ U.1 x hxU a} =
      Ideal.span {X.presheaf.germ V.1 x hxV b} := by
    exact ((congrArg (fun q : X.presheaf.stalk x ↦ Ideal.span {q})
      (X.presheaf.germ_res_apply i x hx a)).symm.trans hs).trans
      (congrArg (fun q : X.presheaf.stalk x ↦ Ideal.span {q})
        (X.presheaf.germ_res_apply j x hx b))
  obtain ⟨u, hu⟩ := Ideal.span_singleton_eq_span_singleton.mp hG
  apply (QuotientGroup.mk'_eq_mk' (N := localUnits X x)).mpr
  refine ⟨Units.map (algebraMap (X.presheaf.stalk x) X.functionField).toMonoidHom u, ⟨u, rfl⟩, ?_⟩
  apply Units.ext
  change X.germToFunctionField U.1 a * algebraMap (X.presheaf.stalk x) X.functionField ↑u =
    X.germToFunctionField V.1 b
  rw [← X.algebraMap_germ_eq_germToFunctionField hxU a,
    ← X.algebraMap_germ_eq_germToFunctionField hxV b, ← map_mul, hu]

/-- The signed Cartier divisor associated to the local equations of an effective ideal. -/
def effectiveCartierToCartier [IsIntegral X] (I : EffectiveCartier X) : CartierDiv X := by
  classical
  choose U hx a ha heq using I.property
  let b (x : X) : X.functionFieldˣ :=
    letI : Nonempty (U x).1 := ⟨⟨x, hx x⟩⟩
    equationOfSection (U x).1 (a x) (mem_nonZeroDivisors_iff_ne_zero.mp (ha x))
  refine Additive.ofMul ⟨fun x ↦ equationClass x.1 (b x.1), ?_⟩
  intro x
  refine ⟨(U x.1).1, hx x.1, homOfLE le_top, b x.1, fun y ↦ ?_⟩
  let : Nonempty (U y.1).1 := ⟨⟨y.1, hx y.1⟩⟩
  let : Nonempty (U x.1).1 := ⟨⟨x.1, hx x.1⟩⟩
  exact effective_equations_agree I.val (U y.1) (U x.1) (a y.1) (a x.1)
    (mem_nonZeroDivisors_iff_ne_zero.mp (ha y.1)) (mem_nonZeroDivisors_iff_ne_zero.mp (ha x.1))
    (heq y.1) (heq x.1) y.1 (hx y.1) y.2

theorem effectiveToCartier : EffectiveToCartier.{u} := by
  intro X _
  refine ⟨effectiveCartierToCartier, fun I V _ b hb hV y ↦ ?_⟩
  unfold effectiveCartierToCartier
  let U := fun x : X ↦ (I.property x).choose
  let hx := fun x : X ↦ (I.property x).choose_spec.choose
  let a := fun x : X ↦ (I.property x).choose_spec.choose_spec.choose
  let ha := fun x : X ↦ (I.property x).choose_spec.choose_spec.choose_spec.1
  let heq := fun x : X ↦ (I.property x).choose_spec.choose_spec.choose_spec.2
  let : Nonempty (U y.1).1 := ⟨⟨y.1, hx y.1⟩⟩
  exact effective_equations_agree I.val (U y.1) V (a y.1) b
    (mem_nonZeroDivisors_iff_ne_zero.mp (ha y.1)) (mem_nonZeroDivisors_iff_ne_zero.mp hb)
    (heq y.1) hV y.1 (hx y.1) y.2

private lemma functionFieldPullback_stalk [IsIntegral X] [IsIntegral Y]
    (f : X ⟶ Y) [IsDominant f] (x : X) (a : Y.presheaf.stalk (f x)) :
    DivisorSpecs.functionFieldPullback f (algebraMap (Y.presheaf.stalk (f x)) Y.functionField a) =
      algebraMap (X.presheaf.stalk x) X.functionField (f.stalkMap x a) := by
  let h : genericPoint X ⤳ x := genericPoint_specializes x
  let hf : f (genericPoint X) ⤳ genericPoint Y := specializes_of_eq (generic_image f)
  change f.stalkMap (genericPoint X)
    (Y.presheaf.stalkSpecializes hf
      (Y.presheaf.stalkSpecializes (genericPoint_specializes (f x)) a)) =
      X.presheaf.stalkSpecializes h (f.stalkMap x a)
  have hh := Y.presheaf.stalkSpecializes_comp_apply hf (genericPoint_specializes (f x)) a
  rw [hh]
  exact f.stalkSpecializes_stalkMap_apply _ _ h a

private def pullbackFiber [IsIntegral X] [IsIntegral Y]
    (f : X ⟶ Y) [IsDominant f] (x : X) : CartierFiber Y (f x) →* CartierFiber X x :=
  QuotientGroup.map _ _ (Units.map (DivisorSpecs.functionFieldPullback f).toMonoidHom) (by
    rintro _ ⟨a, rfl⟩
    refine ⟨Units.map (f.stalkMap x).hom.toMonoidHom a, Units.ext ?_⟩
    exact (functionFieldPullback_stalk f x a.val).symm)

def pullbackCartier [IsIntegral X] [IsIntegral Y] (f : X ⟶ Y) [IsDominant f] :
    CartierDiv Y →+ CartierDiv X :=
  (show cartierSubgroup Y →* cartierSubgroup X from
    { toFun := fun D ↦ ⟨fun x ↦ pullbackFiber f x.1 (D.val ⟨f x.1, trivial⟩), by
        intro x
        obtain ⟨V, hx, i, b, hb⟩ := D.property ⟨f x.1, trivial⟩
        refine ⟨f ⁻¹ᵁ V, hx, homOfLE le_top,
          Units.map (DivisorSpecs.functionFieldPullback f).toMonoidHom b, fun y ↦ ?_⟩
        change pullbackFiber f y.1 (D.val ⟨f y.1, trivial⟩) = _
        rw [show D.val ⟨f y.1, trivial⟩ = _ from hb ⟨f y.1, y.2⟩]
        rfl⟩
      map_one' := Subtype.ext (funext fun x ↦ map_one (pullbackFiber f x.1))
      map_mul' _ _ := Subtype.ext (funext fun x ↦ map_mul (pullbackFiber f x.1) _ _) }).toAdditive

theorem pullbackCartier_equation [IsIntegral X] [IsIntegral Y]
    (f : X ⟶ Y) [IsDominant f] (D : CartierDiv Y) (U : Y.Opens) (a : Y.functionFieldˣ)
    (h : HasEquation D U a) :
    HasEquation (pullbackCartier f D) (f ⁻¹ᵁ U)
      (Units.map (DivisorSpecs.functionFieldPullback f).toMonoidHom a) := by
  intro x
  change pullbackFiber f x.1 (D.toMul.val ⟨f x.1, trivial⟩) = _
  rw [h ⟨f x.1, x.2⟩]
  rfl

private def mulFractional [IsIntegral X] {D E : CartierDiv X} {U : X.Opens}
    (s : FractionalSection D U) (t : FractionalSection E U) :
    FractionalSection (D + E) U :=
  ⟨⟨fun x ↦ fractionalValue s x * fractionalValue t x,
      s.val.property.comp₂ t.val.property (· * ·)⟩, fun x ↦ by
    obtain ⟨f, hf⟩ := QuotientGroup.mk'_surjective (localUnits X x.1) (D.toMul.val ⟨x.1, trivial⟩)
    obtain ⟨g, hg⟩ := QuotientGroup.mk'_surjective (localUnits X x.1) (E.toMul.val ⟨x.1, trivial⟩)
    obtain ⟨a, ha⟩ := s.property x f hf
    obtain ⟨b, hb⟩ := t.property x g hg
    have hfg : equationClass x.1 (f * g) = (D + E).toMul.val ⟨x.1, trivial⟩ :=
      (map_mul _ _ _).trans (congrArg₂ (· * ·) hf hg)
    have he := fractional_stalk_of_representative (D + E) x.1 (f * g) hfg (a * b)
    change InFractionalStalk (D + E) x.1 (s.val.val x * t.val.val x)
    rw [ha, hb]
    have hprod : ((↑f⁻¹ : X.functionField) * algebraMap (X.presheaf.stalk x.1) X.functionField a) *
        ((↑g⁻¹ : X.functionField) * algebraMap (X.presheaf.stalk x.1) X.functionField b) =
        (↑(f * g)⁻¹ : X.functionField) * algebraMap (X.presheaf.stalk x.1) X.functionField (a * b) := by
      rw [mul_inv_rev, Units.val_mul, map_mul]
      ring
    exact hprod ▸ he⟩

open private tensorPresheafDesc extendPresheaf extendPresheaf_fac tensor_frame
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles

private def mulFractionalLinear [IsIntegral X] (D E : CartierDiv X) (U : X.Opensᵒᵖ) :
    FractionalSection D U.unop →ₗ[Γ(X, U.unop)]
      FractionalSection E U.unop →ₗ[Γ(X, U.unop)] FractionalSection (D + E) U.unop where
  toFun s :=
    { toFun := mulFractional s
      map_add' _ _ := Subtype.ext (Subtype.ext (funext fun _ ↦ mul_add _ _ _))
      map_smul' _ _ := Subtype.ext (Subtype.ext (funext fun _ ↦ mul_left_comm _ _ _)) }
  map_add' _ _ := LinearMap.ext fun _ ↦
    Subtype.ext (Subtype.ext (funext fun _ ↦ add_mul _ _ _))
  map_smul' _ _ := LinearMap.ext fun _ ↦
    Subtype.ext (Subtype.ext (funext fun _ ↦ mul_assoc _ _ _))

private def mulAssociatedPresheaf [IsIntegral X] (D E : CartierDiv X) :
    LineBundleSpecs.tensorPresheaf (associatedModule D) (associatedModule E) ⟶
      (associatedModule (D + E)).val :=
  MonoidalCategory.tensorHom (inv (toAssociatedModule D)) (inv (toAssociatedModule E)) ≫
    tensorPresheafDesc (mulFractionalLinear D E)
      (by intros; rfl) ≫ toAssociatedModule (D + E)

private def mulAssociated [IsIntegral X] (D E : CartierDiv X) :
    LineBundleSpecs.tensor (associatedModule D) (associatedModule E) ⟶
      associatedModule (D + E) :=
  extendPresheaf (mulAssociatedPresheaf D E)

private lemma mulAssociated_apply [IsIntegral X] (D E : CartierDiv X) (U : X.Opens)
    (s : FractionalSection D U) (t : FractionalSection E U) :
    (mulAssociated D E).app U (LineBundleSpecs.tensorSection _ _ U
      ((toAssociatedModule D).app (op U) s) ((toAssociatedModule E).app (op U) t)) =
      (toAssociatedModule (D + E)).app (op U) (mulFractional s t) := by
  let A := associatedModule D
  let B := associatedModule E
  let F := PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)
  have hu : LineBundleSpecs.tensorToSheaf A B =
      F.unit.app (LineBundleSpecs.tensorPresheaf A B) := by
    change F.homEquiv _ _ (𝟙 _) = _
    exact F.homEquiv_id _
  let w := ((toAssociatedModule D).app (op U) s ⊗ₜ[Γ(X, U)]
    (toAssociatedModule E).app (op U) t)
  change (mulAssociated D E).app U ((LineBundleSpecs.tensorToSheaf A B).app (op U) w) = _
  rw [hu]
  have h := extendPresheaf_fac (mulAssociatedPresheaf D E)
  refine (congr($(h).app (op U) w)).trans ?_
  have hs : (inv (toAssociatedModule D)).app (op U) ((toAssociatedModule D).app (op U) s) = s :=
    congr($(IsIso.hom_inv_id (toAssociatedModule D)).app (op U) s)
  have ht : (inv (toAssociatedModule E)).app (op U) ((toAssociatedModule E).app (op U) t) = t :=
    congr($(IsIso.hom_inv_id (toAssociatedModule E)).app (op U) t)
  change (toAssociatedModule (D + E)).app (op U)
    (mulFractional
      ((inv (toAssociatedModule D)).app (op U) ((toAssociatedModule D).app (op U) s))
      ((inv (toAssociatedModule E)).app (op U) ((toAssociatedModule E).app (op U) t))) = _
  rw [hs, ht]

private lemma bijective_smul_of_frame {M : X.Modules} {U : X.Opens}
    {s : LineBundleSpecs.Section M U} (hs : IsIso (LineBundleSpecs.sectionMap s)) :
    Function.Bijective (fun a : Γ(X, U) ↦ a • s) := by
  have h := (isIso_sectionMap_iff s).mp hs U le_rfl
  have e : LineBundleSpecs.restrictSection (homOfLE (le_refl U)) s = s := by
    change M.presheaf.map (𝟙 (op U)) s = s
    exact congr($(M.presheaf.map_id (op U)) s)
  change Function.Bijective (fun r : Γ(X, U) ↦ r • LineBundleSpecs.restrictSection
    (homOfLE (le_refl U)) s) at h
  exact (congrArg (fun z : LineBundleSpecs.Section M U ↦
    Function.Bijective (fun r : Γ(X, U) ↦ r • z)) e).mp h

private lemma mulAssociated_isIso [IsIntegral X] (D E : CartierDiv X) :
    IsIso (mulAssociated D E) := by
  apply isIso_of_locally_app
  intro x
  obtain ⟨U, hxU, f, hf⟩ := exists_equation D x
  obtain ⟨V, hxV, g, hg⟩ := exists_equation E x
  refine ⟨U ⊓ V, ⟨hxU, hxV⟩, fun W hW ↦ ?_⟩
  have hfW : HasEquation D W f := fun x ↦ hf ⟨x.1, hW x.2 |>.1⟩
  have hgW : HasEquation E W g := fun x ↦ hg ⟨x.1, hW x.2 |>.2⟩
  have hfg : HasEquation (D + E) W (f * g) := fun x ↦
    (congrArg₂ (· * ·) (hfW x) (hgW x)).trans (map_mul _ _ _).symm
  obtain ⟨s, hs, hfs⟩ := fractionalFrame X D W f hfW
  obtain ⟨t, ht, hft⟩ := fractionalFrame X E W g hgW
  obtain ⟨v, hv, hfv⟩ := fractionalFrame X (D + E) W (f * g) hfg
  have hst : mulFractional s t = v := Subtype.ext (Subtype.ext (funext fun x ↦ by
    change fractionalValue s x * fractionalValue t x = fractionalValue v x
    rw [hs, ht, hv, mul_inv_rev, Units.val_mul, mul_comm]))
  let p := LineBundleSpecs.tensorSection (associatedModule D) (associatedModule E) W ((toAssociatedModule D).app (op W) s)
    ((toAssociatedModule E).app (op W) t)
  let q : LineBundleSpecs.Section (associatedModule (D + E)) W :=
    (toAssociatedModule (D + E)).app (op W) v
  have hp : Function.Bijective (fun a : Γ(X, W) ↦ a • p) :=
    bijective_smul_of_frame (tensor_frame hfs hft)
  have hq : Function.Bijective (fun a : Γ(X, W) ↦ a • q) := bijective_smul_of_frame hfv
  have hh : (mulAssociated D E).app W p = q :=
    (mulAssociated_apply D E W s t).trans (congrArg ((toAssociatedModule (D + E)).app (op W)) hst)
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  apply (hp.of_comp_iff _).mp
  have he : (fun a : Γ(X, W) ↦ (mulAssociated D E).app W (a • p)) =
      (fun a : Γ(X, W) ↦ a • q) := funext fun a ↦
    ((mulAssociated D E).app_smul a p).trans (congrArg (fun z ↦ a • z) hh)
  exact (congrArg Function.Bijective he).mpr hq

theorem associatedTensor : AssociatedTensor.{u} := by
  intro X _ D E
  refine ⟨@asIso _ _ _ _ (mulAssociated D E) (mulAssociated_isIso D E), fun U s t ↦
    ⟨mulFractional s t, fun _ ↦ rfl, mulAssociated_apply D E U s t⟩⟩

private def pullFractionalSection [IsIntegral X] [IsIntegral Y] (f : X ⟶ Y) [IsDominant f]
    {D : CartierDiv Y} {U : Y.Opens} (s : FractionalSection D U) :
    FractionalSection (pullbackCartier f D) (f ⁻¹ᵁ U) := by
  let F := DivisorSpecs.functionFieldPullback f
  let h : (f ⁻¹ᵁ U : X.Opens) → U := fun x ↦ ⟨f x.1, x.2⟩
  have hh : Continuous h := (f.continuous.comp continuous_subtype_val).subtype_mk _
  refine ⟨⟨fun x ↦ F (fractionalValue s (h x)),
    (s.val.property.comp_continuous hh).comp F⟩, fun x ↦ ?_⟩
  obtain ⟨a, ha⟩ := QuotientGroup.mk'_surjective (localUnits Y (f x.1))
    (D.toMul.val ⟨f x.1, trivial⟩)
  obtain ⟨r, hr⟩ := s.property (h x) a ha
  let b := Units.map F.toMonoidHom a
  have hb : equationClass x.1 b = (pullbackCartier f D).toMul.val ⟨x.1, trivial⟩ :=
    congrArg (pullbackFiber f x.1) ha
  have eq : F (fractionalValue s (h x)) = (↑b⁻¹ : X.functionField) *
      algebraMap (X.presheaf.stalk x.1) X.functionField (f.stalkMap x.1 r) :=
    (congrArg (fun z ↦ F z) hr).trans ((map_mul F _ _).trans
      (congrArg (fun z ↦ (↑b⁻¹ : X.functionField) * z) (functionFieldPullback_stalk f x.1 r)))
  change InFractionalStalk (pullbackCartier f D) x.1 (F (fractionalValue s (h x)))
  exact (congrArg (InFractionalStalk (pullbackCartier f D) x.1) eq).mpr
    (fractional_stalk_of_representative _ x.1 b hb (f.stalkMap x.1 r))

set_option backward.isDefEq.respectTransparency false in
private def pullFractionalPresheaf [IsIntegral X] [IsIntegral Y] (f : X ⟶ Y) [IsDominant f]
    (D : CartierDiv Y) : fractionalPresheaf D ⟶
      ((Scheme.Modules.pushforward f).obj (associatedModule (pullbackCartier f D))).val :=
  PresheafOfModules.homMk
    { app U := AddCommGrpCat.ofHom
        { toFun := fun s ↦ (toAssociatedModule (pullbackCartier f D)).app (op (f ⁻¹ᵁ U.unop))
            (pullFractionalSection f s)
          map_zero' := by
            have e : pullFractionalSection f (0 : FractionalSection D U.unop) = 0 :=
              Subtype.ext (Subtype.ext (funext fun _ ↦ map_zero (DivisorSpecs.functionFieldPullback f)))
            exact (congrArg _ e).trans (map_zero
              ((toAssociatedModule (pullbackCartier f D)).app (op (f ⁻¹ᵁ U.unop))).hom)
          map_add' := fun s t ↦ by
            have e : pullFractionalSection f (s + t) = pullFractionalSection f s +
                pullFractionalSection f t :=
              Subtype.ext (Subtype.ext (funext fun _ ↦ map_add
                (DivisorSpecs.functionFieldPullback f) _ _))
            exact (congrArg _ e).trans (map_add
              ((toAssociatedModule (pullbackCartier f D)).app (op (f ⁻¹ᵁ U.unop))).hom _ _) }
      naturality {U V} i := by
        apply AddCommGrpCat.hom_ext
        apply AddMonoidHom.ext
        intro s
        let j := ((Opens.map f.base).map i.unop).op
        exact PresheafOfModules.naturality_apply (toAssociatedModule (pullbackCartier f D)) j
          (pullFractionalSection f s) }
    (fun U r s ↦ by
      have e : pullFractionalSection f (r • s) =
          f.app U.unop r • pullFractionalSection f s := by
        apply Subtype.ext
        apply Subtype.ext
        funext x
        change DivisorSpecs.functionFieldPullback f
          (sectionInField ⟨f x.1, x.2⟩ r * fractionalValue s ⟨f x.1, x.2⟩) =
          sectionInField x (f.app U.unop r) *
            DivisorSpecs.functionFieldPullback f (fractionalValue s ⟨f x.1, x.2⟩)
        rw [map_mul]
        congr 1
        exact (functionFieldPullback_stalk f x.1 _).trans
          (congrArg (algebraMap (X.presheaf.stalk x.1) X.functionField)
            (f.germ_stalkMap_apply U.unop x.1 x.2 r))
      exact (congrArg _ e).trans
        (((toAssociatedModule (pullbackCartier f D)).app (op (f ⁻¹ᵁ U.unop))).hom.map_smul
          (f.app U.unop r) _ ))

private def pullAssociatedAdjoint [IsIntegral X] [IsIntegral Y] (f : X ⟶ Y) [IsDominant f]
    (D : CartierDiv Y) :
    associatedModule D ⟶ (Scheme.Modules.pushforward f).obj
      (associatedModule (pullbackCartier f D)) :=
  let e := @asIso _ _ _ _ (toAssociatedModule D) (toAssociatedModule_isIso D)
  ⟨e.inv ≫ pullFractionalPresheaf f D⟩

/-- The sectionwise map of rational functions induces the pullback comparison. -/
def pullAssociatedHom [IsIntegral X] [IsIntegral Y] (f : X ⟶ Y) [IsDominant f]
    (D : CartierDiv Y) : (Scheme.Modules.pullback f).obj (associatedModule D) ⟶
      associatedModule (pullbackCartier f D) :=
  ((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _).symm (pullAssociatedAdjoint f D)

theorem pullAssociatedHom_apply [IsIntegral X] [IsIntegral Y] (f : X ⟶ Y) [IsDominant f]
    (D : CartierDiv Y) (U : Y.Opens) (s : FractionalSection D U) :
    (pullAssociatedHom f D).app (f ⁻¹ᵁ U)
      (LineBundles.pullbackSection f ((toAssociatedModule D).app (op U) s)) =
      (toAssociatedModule (pullbackCartier f D)).app (op (f ⁻¹ᵁ U)) (pullFractionalSection f s) := by
  let A := Scheme.Modules.pullbackPushforwardAdjunction f
  have ha : A.unit.app (associatedModule D) ≫ (Scheme.Modules.pushforward f).map
      (pullAssociatedHom f D) = pullAssociatedAdjoint f D :=
    (Adjunction.homEquiv_unit A _ _ (pullAssociatedHom f D)).symm.trans
      ((A.homEquiv _ _).apply_symm_apply (pullAssociatedAdjoint f D))
  refine (congr($(ha).app U ((toAssociatedModule D).app (op U) s))).trans ?_
  have hs : (inv (toAssociatedModule D)).app (op U) ((toAssociatedModule D).app (op U) s) = s :=
    congr($(IsIso.hom_inv_id (toAssociatedModule D)).app (op U) s)
  exact congrArg (fun v : FractionalSection D U ↦
    (toAssociatedModule (pullbackCartier f D)).app (op (f ⁻¹ᵁ U)) (pullFractionalSection f v)) hs

open LineBundles (pullbackSection pullbackUnitIso restrictPullbackIso)
open private pullbackSection_map pullbackSection_comp pullbackSection_comp_hom
  restrictPullbackSection_hom pullbackUnitIso_section sectionMap_top unitHom_ext_top
  isIso_app_of_restrictIso from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles

private abbrev pullbackOnTop {M : Y.Modules} (f : X ⟶ Y) {U : Y.Opens}
    (s : LineBundleSpecs.Section M U) (h : (⊤ : X.Opens) ≤ f ⁻¹ᵁ U) :
    LineBundleSpecs.Section ((Scheme.Modules.pullback f).obj M) ⊤ :=
  LineBundleSpecs.restrictSection (homOfLE h) (pullbackSection f s)

private lemma pullbackSection_res {M : Y.Modules} (f : X ⟶ Y) {U V : Y.Opens}
    (i : V ⟶ U) (s : LineBundleSpecs.Section M U) :
    pullbackSection f (LineBundleSpecs.restrictSection i s) =
      LineBundleSpecs.restrictSection ((Opens.map f.base).map i) (pullbackSection f s) :=
  PresheafOfModules.naturality_apply
    ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M).val i.op s

private lemma pullbackOnTop_comp {Z : Scheme.{u}} {M : Z.Modules} (i : X ⟶ Y) (f : Y ⟶ Z)
    {U : Z.Opens} (s : LineBundleSpecs.Section M U) (h : (⊤ : Y.Opens) ≤ f ⁻¹ᵁ U) :
    ((Scheme.Modules.pullbackComp i f).hom.app M).app ⊤
      (pullbackSection i (pullbackOnTop f s h)) =
      pullbackOnTop (i ≫ f) s ((i.preimage_mono h) : (⊤ : X.Opens) ≤ (i ≫ f) ⁻¹ᵁ U) := by
  rw [pullbackSection_res]
  let j : (⊤ : X.Opens) ⟶ (i ≫ f) ⁻¹ᵁ U := (Opens.map i.base).map (homOfLE h)
  let α := (Scheme.Modules.pullbackComp i f).hom.app M
  change α.app ⊤ (LineBundleSpecs.restrictSection j (pullbackSection i (pullbackSection f s))) =
    LineBundleSpecs.restrictSection j (pullbackSection (i ≫ f) s)
  exact (PresheafOfModules.naturality_apply α.val j.op _).trans
    (congrArg (LineBundleSpecs.restrictSection j) (pullbackSection_comp_hom i f U s))

private lemma pullbackOnTop_congr {M : Y.Modules} {f g : X ⟶ Y} (e : f = g)
    {U : Y.Opens} (s : LineBundleSpecs.Section M U) (h : (⊤ : X.Opens) ≤ f ⁻¹ᵁ U)
    (h' : (⊤ : X.Opens) ≤ g ⁻¹ᵁ U) :
    ((Scheme.Modules.pullbackCongr e).hom.app M).app ⊤ (pullbackOnTop f s h) =
      pullbackOnTop g s h' := by
  subst g
  have he : (Scheme.Modules.pullbackCongr (rfl : f = f)).hom.app M =
      𝟙 ((Scheme.Modules.pullback f).obj M) := rfl
  rw [he]
  exact ConcreteCategory.id_apply _

private lemma top_le_preimage_self (U : X.Opens) : (⊤ : U.toScheme.Opens) ≤ U.ι ⁻¹ᵁ U :=
  fun x _ ↦ x.2

private lemma pullbackOnTop_open {M : X.Modules} {U : X.Opens} (s : LineBundleSpecs.Section M U) :
    ((Scheme.Modules.restrictFunctorIsoPullback U.ι).hom.app M).app ⊤
      (LineBundleSpecs.sectionOnOpen s) = pullbackOnTop U.ι s (top_le_preimage_self U) := by
  let j : (⊤ : U.toScheme.Opens) ⟶ U.ι ⁻¹ᵁ U := homOfLE (top_le_preimage_self U)
  let e := (Scheme.Modules.restrictFunctorIsoPullback U.ι).hom.app M
  have h := restrictPullbackSection_hom U.ι M U s
  have hn := PresheafOfModules.naturality_apply e.val j.op
    (LineBundleSpecs.restrictSection (M := M) (homOfLE (U.ι.image_preimage_le U)) s)
  have hc : LineBundleSpecs.sectionOnOpen s =
      (M.restrict U.ι).presheaf.map j.op
        (LineBundleSpecs.restrictSection (M := M) (homOfLE (U.ι.image_preimage_le U)) s) := by
    change M.presheaf.map _ s = M.presheaf.map (U.ι.opensFunctor.map j).op
      (M.presheaf.map (homOfLE (U.ι.image_preimage_le U)).op s)
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
    rfl
  exact (congrArg (e.app ⊤) hc).trans
    (hn.trans (congrArg (LineBundleSpecs.restrictSection j) h))

set_option backward.isDefEq.respectTransparency false in
private lemma restrictPullbackIso_sectionOnOpen {M : Y.Modules} (f : X ⟶ Y) {U : Y.Opens}
    (s : LineBundleSpecs.Section M U) :
    (restrictPullbackIso f U M).hom.app ⊤ (LineBundleSpecs.sectionOnOpen (pullbackSection f s)) =
      pullbackSection (f ∣_ U) (LineBundleSpecs.sectionOnOpen s) := by
  let W := f ⁻¹ᵁ U
  let i := W.ι
  let j := U.ι
  let g := f ∣_ U
  let h := morphismRestrict_ι f U
  let R := Scheme.Modules.restrictFunctorIsoPullback i
  let T := Scheme.Modules.restrictFunctorIsoPullback j
  let E := (Scheme.Modules.pullbackComp i f).app M
  let F := (Scheme.Modules.pullbackCongr h.symm).app M
  let G := (Scheme.Modules.pullbackComp g j).symm.app M
  let a := pullbackOnTop (i ≫ f) s (top_le_preimage_self W)
  let b := pullbackOnTop (g ≫ j) s (g.preimage_mono (top_le_preimage_self U))
  let c := pullbackSection g (pullbackOnTop j s (top_le_preimage_self U))
  have h₁ : E.hom.app ⊤ ((R.hom.app _).app ⊤ (LineBundleSpecs.sectionOnOpen (pullbackSection f s))) = a := by
    let k : (⊤ : W.toScheme.Opens) ⟶ (i ≫ f) ⁻¹ᵁ U :=
      homOfLE (top_le_preimage_self W)
    exact (congrArg (E.hom.app ⊤) (pullbackOnTop_open (pullbackSection f s))).trans
      ((PresheafOfModules.naturality_apply E.hom.val k.op _).trans
        (congrArg (LineBundleSpecs.restrictSection k) (pullbackSection_comp_hom i f U s)))
  have h₂ : F.hom.app ⊤ a = b :=
    pullbackOnTop_congr h.symm s _ _
  have h₃ : G.hom.app ⊤ b = c := by
    have hc := pullbackOnTop_comp g j s (top_le_preimage_self U)
    have hG : G.hom.app ⊤ (G.inv.app ⊤ c) = c :=
      congr($(G.inv_hom_id).app ⊤ c)
    exact (congrArg (G.hom.app ⊤) hc.symm).trans hG
  have h₄ : ((Scheme.Modules.pullback g).map (T.inv.app M)).app ⊤ c =
      pullbackSection g (LineBundleSpecs.sectionOnOpen s) := by
    have hi : (T.inv.app M).app ⊤ (pullbackOnTop j s (top_le_preimage_self U)) =
        LineBundleSpecs.sectionOnOpen s :=
      (congrArg ((T.inv.app M).app ⊤) (pullbackOnTop_open s).symm).trans
        (congr($(T.hom_inv_id_app M).app ⊤ (LineBundleSpecs.sectionOnOpen s)))
    exact (pullbackSection_map g (T.inv.app M) ⊤ _).trans (congrArg (pullbackSection g) hi)
  exact (congrArg _ ((congrArg (G.hom.app ⊤)
    ((congrArg (F.hom.app ⊤) h₁).trans h₂)).trans h₃)).trans h₄

set_option maxHeartbeats 600000 in
private theorem pullback_frame {M : Y.Modules} (f : X ⟶ Y) {U : Y.Opens}
    (s : LineBundleSpecs.Section M U) (hs : IsIso (LineBundleSpecs.sectionMap s)) :
    IsIso (LineBundleSpecs.sectionMap (pullbackSection f s)) := by
  let g := f ∣_ U
  let e := restrictPullbackIso f U M
  let τ := pullbackUnitIso g
  let a := @asIso _ _ _ _ (LineBundleSpecs.sectionMap s) hs
  let b := τ.symm ≪≫ (Scheme.Modules.pullback g).mapIso a ≪≫ e.symm
  have h₁ : τ.inv.app ⊤ (1 : Γ((f ⁻¹ᵁ U).toScheme, ⊤)) =
      pullbackSection (M := LineBundleSpecs.unit U.toScheme) g (1 : Γ(U.toScheme, ⊤)) := by
    have he := pullbackUnitIso_section g ⊤ (1 : Γ(U.toScheme, ⊤))
    have hmap : g.app ⊤ (1 : Γ(U.toScheme, ⊤)) = (1 : Γ((f ⁻¹ᵁ U).toScheme, ⊤)) :=
      map_one (g.app ⊤).hom
    exact (congrArg (τ.inv.app ⊤) (hmap.symm.trans he.symm)).trans
      (congr($(τ.hom_inv_id).app ⊤
        (pullbackSection (M := LineBundleSpecs.unit U.toScheme) g (1 : Γ(U.toScheme, ⊤)))))
  have h₂ : e.inv.app ⊤ (pullbackSection g (LineBundleSpecs.sectionOnOpen s)) =
      LineBundleSpecs.sectionOnOpen (pullbackSection f s) :=
    (congrArg (e.inv.app ⊤) (restrictPullbackIso_sectionOnOpen f s).symm).trans
      (congr($(e.hom_inv_id).app ⊤ (LineBundleSpecs.sectionOnOpen (pullbackSection f s))))
  let R := M.restrict U.ι
  let L := (Scheme.Modules.pullback g).obj (LineBundleSpecs.unit U.toScheme)
  let oneU : Γ(U.toScheme, ⊤) := 1
  let oneW : Γ((f ⁻¹ᵁ U).toScheme, ⊤) := 1
  let p1 : LineBundleSpecs.Section L ⊤ :=
    pullbackSection (M := LineBundleSpecs.unit U.toScheme) g oneU
  let v : LineBundleSpecs.Section R ⊤ := LineBundleSpecs.sectionOnOpen s
  let B := (Scheme.Modules.pullback g).map a.hom
  have hmap : B.app ⊤ p1 = pullbackSection (U := ⊤) g (a.hom.app ⊤ oneU) :=
    pullbackSection_map g a.hom ⊤ oneU
  have hsec : a.hom.app ⊤ oneU = v := sectionMap_top s
  have hmap' : B.app ⊤ (τ.inv.app ⊤ oneW) = pullbackSection (U := ⊤) g v :=
    (congrArg (B.app ⊤) h₁).trans (hmap.trans
      (congrArg (fun t : LineBundleSpecs.Section R ⊤ ↦ pullbackSection (U := ⊤) g t) hsec))
  have heval : b.hom.app ⊤ oneW = LineBundleSpecs.sectionOnOpen (pullbackSection f s) :=
    (congrArg (e.inv.app ⊤) hmap').trans h₂
  have hb : b.hom = LineBundleSpecs.sectionMap (pullbackSection f s) :=
    unitHom_ext_top (heval.trans (sectionMap_top (pullbackSection f s)).symm)
  exact (congrArg (fun k ↦ IsIso k) hb).mp b.isIso_hom

private theorem pullAssociatedHom_isIso [IsIntegral X] [IsIntegral Y] (f : X ⟶ Y) [IsDominant f]
    (D : CartierDiv Y) : IsIso (pullAssociatedHom f D) := by
  apply isIso_of_locally_app
  intro x
  obtain ⟨U, hx, a, hU⟩ := exists_equation D (f x)
  let W := f ⁻¹ᵁ U
  let b := Units.map (DivisorSpecs.functionFieldPullback f).toMonoidHom a
  let A := (Scheme.Modules.pullback f).obj (associatedModule D)
  let B := associatedModule (pullbackCartier f D)
  obtain ⟨s, hs, hfs⟩ := fractionalFrame Y D U a hU
  obtain ⟨t, ht, hft⟩ := fractionalFrame X (pullbackCartier f D) W b
    (pullbackCartier_equation f D U a hU)
  let p : LineBundleSpecs.Section A W := pullbackSection f ((toAssociatedModule D).app (op U) s)
  let q : LineBundleSpecs.Section B W := (toAssociatedModule (pullbackCartier f D)).app (op W) t
  have he : pullFractionalSection f s = t := by
    apply Subtype.ext
    apply Subtype.ext
    funext y
    change DivisorSpecs.functionFieldPullback f (fractionalValue s ⟨f y.1, y.2⟩) =
      fractionalValue t y
    rw [hs, ht]
    rfl
  have hpq : (pullAssociatedHom f D).app W p = q :=
    (pullAssociatedHom_apply f D U s).trans (congrArg
      ((toAssociatedModule (pullbackCartier f D)).app (op W)) he)
  have hp : IsIso (LineBundleSpecs.sectionMap p) := pullback_frame f _ hfs
  refine ⟨W, hx, fun V hV ↦ ?_⟩
  let i : V ⟶ W := homOfLE hV
  let p' : LineBundleSpecs.Section A V := LineBundleSpecs.restrictSection i p
  let q' : LineBundleSpecs.Section B V := LineBundleSpecs.restrictSection i q
  have hbp : Function.Bijective (fun r : Γ(X, V) ↦ r • p') :=
    (isIso_sectionMap_iff p).mp hp V hV
  have hbq : Function.Bijective (fun r : Γ(X, V) ↦ r • q') :=
    (isIso_sectionMap_iff q).mp hft V hV
  have hpq' : (pullAssociatedHom f D).app V p' = q' :=
    (PresheafOfModules.naturality_apply (pullAssociatedHom f D).val i.op p).trans
      (congrArg (LineBundleSpecs.restrictSection i) hpq)
  apply (ConcreteCategory.isIso_iff_bijective ((pullAssociatedHom f D).app V)).mpr
  apply (hbp.of_comp_iff _).mp
  have he' : (fun r : Γ(X, V) ↦ (pullAssociatedHom f D).app V (r • p')) =
      (fun r : Γ(X, V) ↦ r • q') := funext fun r ↦
    ((pullAssociatedHom f D).app_smul r p').trans (congrArg (fun z ↦ r • z) hpq')
  exact (congrArg Function.Bijective he').mpr hbq

theorem cartierPullback : CartierPullback.{u} := by
  intro X Y _ _ f _
  refine ⟨pullbackCartier f, pullbackCartier_equation f, fun D ↦ ?_⟩
  exact ⟨@asIso _ _ _ _ (pullAssociatedHom f D) (pullAssociatedHom_isIso f D)⟩

end

end SchemeFoundations.CartierAndWeilDivisors
