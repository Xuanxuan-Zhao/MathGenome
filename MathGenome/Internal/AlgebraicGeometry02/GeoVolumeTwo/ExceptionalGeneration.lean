import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProjTautologicalQuotient
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.FinitePullbackAmple
import Mathlib.Algebra.Module.Submodule.Union
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.WeakNullstellensatz
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.ExceptionalDual
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProjectiveIdealGenerators
import Mathlib.LinearAlgebra.Dual.Lemmas
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.ExceptionalGeneration

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing
open GeoVolumeTwo.ExceptionalDual GeoVolumeTwo.RationalSections GeoVolumeTwo.RationalBlowup
open SchemeFoundations.LineBundleSpecs (unit GloballyGenerated)
open Specs.SchemeFoundations.BlowupOfIdeal
open SchemeFoundations.DerivedSchemeSections (sections baseScalars)
universe u
noncomputable section
namespace GeoVolumeTwo.ExceptionalGeneration
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

lemma embeddingDimension (A : CommRingCat.{u}) [IsNoetherianRing A] [IsLocalRing A]
    (hd : ringDimension A = 2) (hs : ¬ IsRegularLocalRing A) :
    3 ≤ Module.finrank (ResidueField A) (CotangentSpace A) := by
  have h := ringKrullDim_le_spanFinrank_maximalIdeal A
  rw [spanFinrank_maximalIdeal_eq_finrank_cotangentSpace] at h
  rw [IsRegularLocalRing.iff_finrank_cotangentSpace] at hs
  unfold ringDimension at hd
  have hlt := lt_of_le_of_ne h (Ne.symm hs)
  rw [hd] at hlt
  change 2 < _
  exact_mod_cast hlt

lemma cotangentRank {A : Type u} [CommRing A] [IsLocalRing A]
    {V : Type u} [AddCommGroup V] [Module (ResidueField A) V]
    (q : maximalIdeal A → V) (hs : Function.Surjective q)
    (ha : ∀ x y, q (x+y) = q x + q y)
    (hm : ∀ (r : A) x, q (r • x) = residue A r • q x)
    (hk : ∀ x, q x = 0 ↔ x.val ∈ maximalIdeal A ^ 2) :
    Module.finrank (ResidueField A) V = Module.finrank (ResidueField A) (CotangentSpace A) := by
  let t := toCotangentSpace A
  have ht : Function.Surjective t := Ideal.toCotangent_surjective _
  choose g hg using ht
  have ht : Function.Surjective t := Ideal.toCotangent_surjective _
  have he (x : maximalIdeal A) : q (g (t x)) = q x := by
    have eq := (Ideal.toCotangent_eq _).mp (hg (t x))
    have h := (hk (g (t x) - x)).mpr eq
    rw [← sub_add_cancel (g (t x)) x,ha,h,zero_add]
  let F : CotangentSpace A →ₗ[ResidueField A] V :=
    { toFun := fun x => q (g x)
      map_add' := by
        intro x y
        obtain ⟨a,rfl⟩ := ht x
        obtain ⟨b,rfl⟩ := ht y
        rw [← map_add, he,he,he,ha]
      map_smul' := by
        intro r x
        obtain ⟨a,rfl⟩ := ht x
        obtain ⟨s,rfl⟩ := residue_surjective r
        change q (g (residue A s • t a)) = residue A s • q (g (t a))
        rw [← map_smulₛₗ,he,he,hm] }
  have hb : Function.Bijective F := by
    constructor
    · rw [injective_iff_map_eq_zero]
      intro x hx
      obtain ⟨a,rfl⟩ := ht x
      change q (g (t a)) = 0 at hx
      rw [he,hk] at hx
      exact (Ideal.toCotangent_eq_zero _ _).mpr hx
    · intro x
      obtain ⟨a,rfl⟩ := hs x
      exact ⟨t a,he a⟩
  exact (LinearEquiv.ofBijective F hb).finrank_eq.symm

open private closed_pushforward_annihilated closed_unit_isIso coherent_isQuasicoherent
  closed_pullback_coherent from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CoherentModules
open Scheme.Modules (pullbackPushforwardAdjunction pushforward)
open Specs.SchemeFoundations.ExceptionalPointConormal (IdealSheafCondition idealPresheaf)
open Specs.SchemeFoundations.SmoothCenterBlowupCharts (idealModule)
variable {X Y : Scheme.{u}}

lemma restrictionIso [IsLocallyNoetherian X] (i : Y ⟶ X) [IsClosedImmersion i]
    (J : X.IdealSheafData) (hj : i.ker = J)
    (c : ∀ n : ℕ, IdealSheafCondition (J ^ n)) (n : ℕ) :
    Nonempty (layer J c n ≅ (pushforward i).obj
      ((modulePullback i).obj (idealModule (J ^ n)))) := by
  let f := step J c n
  let P := Scheme.Modules.pullback i
  let adj := pullbackPushforwardAdjunction i
  have hf : P.map f = 0 := by
    apply (adj.homEquiv _ _).injective
    rw [adj.homAddEquiv_zero, Adjunction.homEquiv_unit, adj.unit_naturality]
    apply stepKilled J c n
    have h := closed_pushforward_annihilated i (P.obj (modI (J ^ n)))
    rw [hj] at h
    exact h
  have hp : IsIso (P.map (cokernel.π f)) := by
    let e := PreservesCokernel.iso P f ≪≫ cokernelIsoOfEq hf
    have h : P.map (cokernel.π f) ≫ e.hom = cokernel.π (0 : P.obj _ ⟶ P.obj _) := by
      simp [e]
    exact IsIso.of_isIso_fac_right h
  have := coherent_isQuasicoherent
    (SchemeFoundations.CoherentModules.coherent_kernel_cokernel f (cohIdeal _).choose_spec
      (cohIdeal _).choose_spec).2
  have hu : IsIso (adj.unit.app (cokernel f)) := closed_unit_isIso i _ (by
    rw [hj]
    exact layerKilled J c n)
  obtain ⟨e⟩ := isoI (J ^ n)
  exact ⟨asIso (adj.unit.app (cokernel f)) ≪≫ (pushforward i).mapIso
    ((asIso (P.map (cokernel.π f))).symm ≪≫ P.mapIso e.symm)⟩

variable {k : Type u} [Field k]
abbrev global (p : X ⟶ Spec (.of k)) (F : X.Modules) :=
  (sections ⊤ ⋙ baseScalars p ⊤).obj F

lemma scalar (p : X ⟶ Spec (.of k)) (F : X.Modules) (r : k) (s : Γ(F,⊤)) :
    r • (show global p F from s) =
      (show global p F from ((Scheme.ΓSpecIso (.of k)).inv ≫ p.appTop) r • s) := by
  change (((Scheme.ΓSpecIso (.of k)).inv ≫ p.appLE ⊤ ⊤ le_top).hom r) • s = _
  erw [Scheme.Hom.appLE_eq_app]

lemma unitRank (p : X ⟶ Spec (.of k))
    (hp : Function.Bijective ((Scheme.ΓSpecIso (.of k)).inv ≫ p.appTop)) :
    Module.finrank k (global p (unit X)) = 1 := by
  let g := ((Scheme.ΓSpecIso (.of k)).inv ≫ p.appTop).hom
  let f : k →ₗ[k] global p (unit X) :=
    { toFun := fun x => g x
      map_add' := map_add g
      map_smul' := by
        intro r x
        exact (map_mul g r x).trans (scalar p (unit X) r (g x)).symm }
  exact (LinearEquiv.ofBijective f hp).finrank_eq.symm.trans (Module.finrank_self _)

open Specs.SchemeFoundations.ExceptionalPointConormal (IdealSheafCondition)
open Scheme.Modules (pushforward)
lemma lineRank (A : CommRingCat.{u}) [IsLocalRing A]
    (hs : Sections (B A).hom)
    (c : ∀ n : ℕ, IdealSheafCondition (imageIdeal (center A) (B A).hom ^ n))
    (hg : Graded _ c (B A).hom)
    (e : layer _ c 1 ≅ (pushforward (inc A)).obj (L A)) :
    Module.finrank (ResidueField A) (global (E A).hom (L A)) =
      Module.finrank (ResidueField A) (CotangentSpace A) := by
  let J := imageIdeal (center A) (B A).hom
  let f := (Scheme.ΓSpecIso A).inv ≫ (B A).hom.appTop
  let g := (Scheme.ΓSpecIso (CommRingCat.of (ResidueField A))).inv ≫ (E A).hom.appTop
  have := hs.1
  have hf : Function.Bijective f := ConcreteCategory.bijective_of_isIso f
  have eq : f ≫ (inc A).appTop = CommRingCat.ofHom (residue A) ≫ g := by
    have hc : inc A ≫ (B A).hom = (E A).hom ≫ point A := pullback.condition
    unfold point at hc
    unfold f g
    rw [Category.assoc,← Scheme.Hom.comp_appTop,hc,Scheme.Hom.comp_appTop,
      ← Category.assoc,← Scheme.ΓSpecIso_inv_naturality,Category.assoc]
  have he (x : A) : (inc A).appTop (f x) = g (residue A x) :=
    congrArg (fun k : A ⟶ Γ((E A).left,⊤) => k x) eq
  have hj : powerSections J ⊤ 1 = (maximalIdeal A).map f.hom := by
    simpa only [pow_one] using (hs.2 1).1
  let a : maximalIdeal A → powerSections J ⊤ 1 := fun x =>
    ⟨f x.val, hj.symm ▸ Ideal.mem_map_of_mem _ x.property⟩
  have ha : Function.Surjective a := by
    intro y
    have hy := hj.le y.property
    rw [Ideal.mem_map_iff_of_surjective _ hf.surjective] at hy
    obtain ⟨x,hx,hxy⟩ := hy
    exact ⟨⟨x,hx⟩,Subtype.ext hxy⟩
  let b := cokernel.π (step J c 1) ≫ e.hom
  have hb : Function.Bijective (e.hom.app ⊤) :=
    ConcreteCategory.bijective_of_isIso ((sections ⊤).map e.hom)
  obtain ⟨_,hred,hker⟩ := hg.1 1
  apply cotangentRank (A := A) (V := global (E A).hom (L A)) (fun x => b.app ⊤ (a x))
  · exact hb.surjective.comp (hred.comp ha)
  · intro x y
    have hadd : a (x+y) = a x + a y := Subtype.ext (map_add f.hom _ _)
    rw [hadd]
    exact (b.val.app (.op ⊤)).hom.map_add _ _
  · intro r x
    have hm : a (r • x) = f r • a x := Subtype.ext (map_mul f.hom _ _)
    rw [hm,Scheme.Modules.Hom.app_smul]
    refine Eq.trans ?_ (scalar (E A).hom (L A) (residue A r) (b.app ⊤ (a x))).symm
    change (inc A).appTop (f r) • (show Γ(L A,⊤) from b.app ⊤ (a x)) = _
    rw [he]
  · intro x
    change e.hom.app ⊤ (reduce J c 1 (a x)) = 0 ↔ _
    rw [map_eq_zero_iff _ hb.injective,hker]
    constructor
    · rintro ⟨z,hz,hzx⟩
      have : z = x.val := hf.injective hzx
      exact this ▸ hz
    · exact fun hx => ⟨x.val,hx,rfl⟩

open private isIso_of_affineSections from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.PolynomialTensorSheafCoproduct
open Specs.SchemeFoundations.ClosedSubschemes (idealSections)

lemma zeroth [IsLocallyNoetherian X] (J : X.IdealSheafData) :
    Nonempty (idealModule (J ^ 0) ≅ unit X) := by
  obtain ⟨e⟩ := isoI (J ^ 0)
  let f : modI (J ^ 0) ⟶ unit X := ⟨(idealPresheaf _).ι⟩
  have : IsIso f := by
    apply isIso_of_affineSections
    intro U hu
    apply (ConcreteCategory.isIso_iff_bijective _).mpr
    constructor
    · exact fun x y h => Subtype.ext h
    · intro x
      have hx : (show Γ(X,U) from x) ∈ idealSections (J ^ 0) U := by
        rw [SchemeFoundations.ClosedSubschemes.ideal_sections_on_affine _ ⟨U,hu⟩]
        change (show Γ(X,U) from x) ∈ J.ideal ⟨U,hu⟩ ^ 0
        rw [pow_zero,Ideal.one_eq_top]
        exact Submodule.mem_top
      exact ⟨(show idealSections (J ^ 0) U from ⟨_,hx⟩),rfl⟩
  exact ⟨e ≪≫ asIso f⟩

attribute [local instance] HasDerivedCategory.standard

lemma vanishing [IsLocallyNoetherian X] (i : Y ⟶ X) [IsClosedImmersion i]
    {F : Y.Modules} (hF : IsCoherent F) {G : X.Modules}
    (e : G ≅ (pushforward i).obj F)
    (hv : Subsingleton ((cohomology (X := X) ⊤ 1).obj G)) :
    Subsingleton ((cohomology (X := Y) ⊤ 1).obj F) := by
  have hz := (ModuleCat.isZero_iff_subsingleton.mpr hv).of_iso ((cohomology ⊤ 1).mapIso e.symm)
  obtain ⟨L,hL⟩ := ZCoh.affineComparison i ⊤
  have : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian i
  have he := hL F (coherent_isQuasicoherent hF) 1
  have ans := ModuleCat.isZero_iff_subsingleton.mp (hz.of_iso
    (asIso ((Specs.SchemeFoundations.AcyclicPushforwardCohomology.rowEdgeValue i ⊤ L 1).app F)).symm)
  exact ans

open private coherent_of_iso from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CoherentModules

lemma dimensions (A : CommRingCat.{u}) [IsLocalRing A]
    [IsLocallyNoetherian (B A).left] [IsClosedImmersion (inc A)]
    (hj : (inc A).ker = imageIdeal (center A) (B A).hom)
    (hp : Function.Bijective ((Scheme.ΓSpecIso (CommRingCat.of (ResidueField A))).inv ≫
      (E A).hom.appTop))
    (hs : Sections (B A).hom)
    (c : ∀ n : ℕ, IdealSheafCondition (imageIdeal (center A) (B A).hom ^ n))
    (hg : Graded _ c (B A).hom) :
    cohomologyDimension (E A).hom (unit (E A).left) 0 = 1 ∧
    cohomologyDimension (E A).hom (L A) 0 = Module.finrank (ResidueField A) (CotangentSpace A) ∧
    Subsingleton ((cohomology (X := (E A).left) ⊤ 1).obj (unit (E A).left)) ∧
    Subsingleton ((cohomology (X := (E A).left) ⊤ 1).obj (L A)) := by
  let J := imageIdeal (center A) (B A).hom
  have : IsLocallyNoetherian (E A).left := LocallyOfFiniteType.isLocallyNoetherian (inc A)
  obtain ⟨e₀⟩ := restrictionIso (inc A) J hj c 0
  obtain ⟨e₁⟩ := restrictionIso (inc A) J hj c 1
  obtain ⟨a⟩ := zeroth J
  let e := e₀ ≪≫ (pushforward (inc A)).mapIso
    ((modulePullback (inc A)).mapIso a ≪≫ SchemeFoundations.LineBundles.pullbackUnitIso (inc A))
  have h₀ := vanishing (inc A)
    (SchemeFoundations.CoherentModules.coherent_structure_sheaf _) e (hg.1 0).1
  let b : layer J c 1 ≅ (pushforward (inc A)).obj (L A) :=
    e₁ ≪≫ (pushforward (inc A)).mapIso ((modulePullback (inc A)).mapIso
      (eqToIso (congrArg idealModule (show J ^ 1 = J from pow_one J))))
  obtain ⟨v⟩ := isoI J
  have h₁ := vanishing (inc A) (closed_pullback_coherent (inc A) _
    (coherent_of_iso v.symm (cohIdeal J).choose_spec)) b (hg.1 1).1
  obtain ⟨t,_⟩ := ZCoh.degreeZero.2 (E A).hom ⊤
  exact ⟨(t.app _).toLinearEquiv.finrank_eq.trans (unitRank _ hp),
    (t.app _).toLinearEquiv.finrank_eq.trans (lineRank A hs c hg b), h₀,h₁⟩

open LinearAlgebraicGroups.Specs.ArithmeticCohomologyBaseChange (multiply)
open private sections_epi_of_kernel_vanishing from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.VanishingIdealAffineNeighborhoods
open private generates_iff from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SerreVanishingFiniteness

variable {p : X ⟶ Spec (.of k)} {D G F : X.Modules}

lemma homVanish (hd : CurveDuality p D) (hG : IsCoherent G)
    (hv : Subsingleton ((cohomology (X := X) ⊤ 1).obj G)) (f : G ⟶ D) : f = 0 := by
  obtain ⟨tr,ht⟩ := hd.1
  apply (ht G hG).injective
  have h : Subsingleton ((baseCohomology p ⊤ 1).obj G) := hv
  exact congrArg (fun g : (baseCohomology p ⊤ 1).obj G ⟶ (baseCohomology p ⊤ 1).obj D =>
    tr.comp g.hom) ((ModuleCat.isZero_iff_subsingleton.mpr h).eq_of_src _ _)

lemma firstVanish (hd : CurveDuality p D) (hG : IsCoherent G)
    (hf : ∀ f : G ⟶ D, f = 0) :
    Subsingleton ((cohomology (X := X) ⊤ 1).obj G) := by
  obtain ⟨tr,ht⟩ := hd.1
  suffices Subsingleton ((baseCohomology p ⊤ 1).obj G) from this
  apply subsingleton_of_forall_eq 0
  intro x
  apply (Module.forall_dual_apply_eq_zero_iff k x).mp
  intro l
  obtain ⟨f,rfl⟩ := (ht G hG).surjective l
  obtain ⟨g,hg⟩ := (ht G hG).surjective 0
  rw [show f = g from (hf f).trans (hf g).symm,hg]
  rfl

lemma endInverse (hd : CurveDuality p D) (hc : IsCoherent D)
    (f : D ⟶ D) (hf : f ≠ 0) : ∃ g : D ⟶ D, f ≫ g = 𝟙 D := by
  let H := baseCohomology p ⊤ 1
  obtain ⟨tr,ht⟩ := hd.1
  have faithful (a b : D ⟶ D) (h : H.map a = H.map b) : a = b := by
    apply (ht D hc).injective
    exact congrArg (fun g : H.obj D ⟶ H.obj D => tr.comp g.hom) h
  obtain ⟨r,rfl⟩ := hd.2.2.2.surjective f
  have hr : r ≠ 0 := by
    intro h
    apply hf
    subst r
    apply Scheme.Modules.hom_ext
    intro U
    apply AddCommGrpCat.ext
    intro s
    change (LinearAlgebraicGroups.Specs.OrderedCechComparison.groundRingHomOpen (Over.mk p) U 0) • s = (0 : Γ(D,U))
    rw [map_zero,zero_smul]
  refine ⟨multiply (Over.mk p) r⁻¹ D,faithful _ _ ?_⟩
  rw [Functor.map_comp,ZCoh.scalarAction,ZCoh.scalarAction,H.map_id]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change r⁻¹ • r • x = x
  exact inv_smul_smul₀ hr x

/-- A strict enlargement cannot retract onto the dualizing sheaf if the
quotient has no first cohomology and admits no map into the enlargement. -/
lemma strictHom [IsLocallyNoetherian X] (hd : CurveDuality p D) (hc : IsCoherent D) (hG : IsCoherent G)
    (i : D ⟶ G) (hi : ¬ IsIso i)
    (hv : Subsingleton ((cohomology (X := X) ⊤ 1).obj (cokernel i)))
    (ht : ∀ g : cokernel i ⟶ G, g = 0) (f : G ⟶ D) : f = 0 := by
  by_cases h : i ≫ f = 0
  · have hq := (SchemeFoundations.CoherentModules.coherent_kernel_cokernel i hc hG).2
    have he := homVanish hd hq hv (cokernel.desc i f h)
    rw [← cokernel.π_desc i f h,he,comp_zero]
  obtain ⟨g,hg⟩ := endInverse hd hc _ h
  let r := f ≫ g
  have hr : i ≫ r = 𝟙 D := by exact (Category.assoc i f g).symm.trans hg
  have hz : i ≫ (r ≫ i - 𝟙 G) = 0 := by
    rw [Preadditive.comp_sub,← Category.assoc,hr,Category.id_comp,Category.comp_id,sub_self]
  have he := ht (cokernel.desc i _ hz)
  have hri : r ≫ i = 𝟙 G := by
    apply sub_eq_zero.mp
    rw [← cokernel.π_desc i _ hz,he,comp_zero]
  exact (hi ⟨r,hr,hri⟩).elim

open private unitHom_ext_top from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CoherentModules
open private unitSectionMap unitSectionMap_app from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles

/-- A nonzero global section of F rules out equality of the kernel
with any copy of the dualizing sheaf contained in it. -/
lemma strictOfSection [IsLocallyNoetherian X] (hd : CurveDuality p D)
    (hv : Subsingleton ((cohomology (X := X) ⊤ 1).obj (unit X)))
    (q : F ⟶ G) (hk : ∀ s, q.app ⊤ s = 0)
    (s : Γ(F,⊤)) (hs : s ≠ 0) (i : D ⟶ kernel q) : ¬ IsIso i := by
  intro hi
  have hz : unitSectionMap F s ≫ q = 0 := by
    apply unitHom_ext_top
    change q.app ⊤ ((unitSectionMap F s).app ⊤ (1 : Γ(X,⊤))) = 0
    rw [unitSectionMap_app, SchemeFoundations.LineBundles.restrictSection_self, one_smul,hk]
  let a := kernel.lift q (unitSectionMap F s) hz
  have ha := homVanish hd (SchemeFoundations.CoherentModules.coherent_structure_sheaf X) hv
    (a ≫ inv i)
  have hzero : a = 0 := by rw [← cancel_mono (inv i),ha,zero_comp]
  have he : unitSectionMap F s = 0 := by
    rw [← kernel.lift_ι q (unitSectionMap F s) hz, show kernel.lift q _ hz = 0 from hzero,zero_comp]
  apply hs
  have he' : (unitSectionMap F s).app ⊤ (1 : Γ(X,⊤)) = s := by
    rw [unitSectionMap_app, SchemeFoundations.LineBundles.restrictSection_self, one_smul]
  rw [← he',he]
  rfl

variable (A : CommRingCat.{u}) [IsNoetherianRing A] [IsLocalRing A] [IsDomain A]
  [IsIntegrallyClosed A] [IsAlgClosed (ResidueField A)]

theorem degree (hd : ringDimension A = 2) (hn : ¬ IsRegularLocalRing A)
    (hs : SurfacePresentation (Spec A)) (hr : NormalModificationVanishing (Spec A)) :
    let χ := fun F : (E A).left.Modules =>
      (cohomologyDimension (E A).hom F 0 : ℤ) - cohomologyDimension (E A).hom F 1
    let d := χ (L A) - χ (unit (E A).left)
    d = (Module.finrank (ResidueField A) (CotangentSpace A) : ℤ) - 1 ∧ 2 ≤ d := by
  obtain ⟨_,_,_,_,hm,sec,_,c,hg⟩ := RationalBlowup.result A hd hs hr
  have := closedFibre A
  have := SurfaceModels.noetherian (SurfaceModels.transfer _ hm.1 hs)
  obtain ⟨h₀,hL,h₁,h₂⟩ := dimensions A (fibreIdeal A) (residueConstants A hd hs hr) sec c hg
  have hv (F : (E A).left.Modules) (h : Subsingleton ((cohomology (X := (E A).left) ⊤ 1).obj F)) :
      cohomologyDimension (E A).hom F 1 = 0 := by
    have : Subsingleton ((baseCohomology (E A).hom ⊤ 1).obj F) := h
    exact Module.finrank_zero_of_subsingleton
  dsimp only
  rw [h₀,hL,hv _ h₁,hv _ h₂]
  have h := embeddingDimension A hd hn
  omega

open private affine_sections_surjective from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProjectiveIdealGenerators
open scoped Pointwise

lemma allMaximal {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M]
    [Module.Finite R M] (N : Submodule R M)
    (h : ∀ I : Ideal R, I.IsMaximal → ⊤ ≤ N ⊔ I • (⊤ : Submodule R M)) : N = ⊤ := by
  have ht : N.colon Set.univ = ⊤ := by
    by_contra hne
    obtain ⟨I,hI,hle⟩ := Ideal.exists_le_maximal _ hne
    obtain ⟨r,hr,hr'⟩ := Submodule.exists_sub_one_mem_and_smul_le_of_fg_of_le_sup
      Module.Finite.fg_top le_rfl (h I hI)
    have hrI : r ∈ I := by
      apply hle
      apply Submodule.mem_colon.mpr
      intro x _
      exact hr' (Submodule.smul_mem_pointwise_smul x r _ Submodule.mem_top)
    exact hI.ne_top ((Ideal.eq_top_iff_one I).mpr (by simpa using I.sub_mem hrI hr))
  have h1 := Submodule.mem_colon.mp (show (1 : R) ∈ N.colon Set.univ from ht.symm ▸ Submodule.mem_top)
  exact eq_top_iff.mpr fun x _ => by simpa using h1 x (Set.mem_univ x)

def fromGlobal (F : X.Modules) (U : X.Opens) : Submodule Γ(X,U) Γ(F,U) :=
  Submodule.span _ (Set.range (fun s : Γ(F,⊤) => F.val.map U.leTop.op s))

lemma nakayamaGeneration [IsLocallyNoetherian X] (hF : IsCoherent F)
    (h : ∀ V : X.Opens, ∀ x ∈ V, ∃ U : X.affineOpens, U.val ≤ V ∧ x ∈ U.val ∧
      ∀ I : Ideal Γ(X,U.val), I.IsMaximal →
      ∃ i : D ⟶ F, (∀ w, i.app U.val w ∈ I • (⊤ : Submodule Γ(X,U.val) Γ(F,U.val))) ∧
        ∀ z : Γ(F,U.val), ∃ w, z - i.app U.val w ∈ fromGlobal F U.val) :
    GloballyGenerated F := by
  apply (generates_iff _).mpr
  intro G f g he
  apply localExt
  intro V x hx
  obtain ⟨⟨U,hU⟩,hUV,hxU,hh⟩ := h V x hx
  refine ⟨⟨U,hU⟩,hUV,hxU,?_⟩
  have : Module.Finite Γ(X,U) Γ(F,U) :=
    (((SchemeFoundations.CoherentModules.coherent_iff_finite_affine_sections X F).mp hF) U hU).2
  have ht : fromGlobal F U = ⊤ := by
    apply allMaximal
    intro I hI z _
    obtain ⟨i,hi,hz⟩ := hh I hI
    obtain ⟨w,hw⟩ := hz z
    exact Submodule.mem_sup.mpr ⟨_,hw,_,hi w,sub_add_cancel _ _⟩
  have hle : fromGlobal F U ≤ LinearMap.ker
      ((f.val.app (.op U)).hom - (g.val.app (.op U)).hom) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨s,rfl⟩
    exact sub_eq_zero.mpr (restrictEq (he s) U)
  rw [ht] at hle
  exact fun z => sub_eq_zero.mp (hle (Submodule.mem_top (x := z)))

open private coherent_biprod from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CoherentModules
variable {P : X.Modules}

lemma spanOfEpi [IsLocallyNoetherian X] (hD : IsCoherent D) (hP : IsCoherent P)
    (hF : IsCoherent F) (i : D ⟶ F) (e : P ⟶ F) [Epi (biprod.desc i e)]
    (U : X.affineOpens) (he : ∀ v, e.app U.val v ∈ fromGlobal F U.val)
    (z : Γ(F,U.val)) : ∃ w, z - i.app U.val w ∈ fromGlobal F U.val := by
  have := coherent_isQuasicoherent (coherent_biprod hD hP)
  have := coherent_isQuasicoherent hF
  obtain ⟨a,rfl⟩ := affine_sections_surjective U.property (biprod.desc i e) z
  have eq : biprod.desc i e = biprod.fst ≫ i + biprod.snd ≫ e := by
    apply biprod.hom_ext' <;> simp [Preadditive.comp_add]
  refine ⟨(biprod.fst : D ⊞ P ⟶ D).app U.val a,?_⟩
  rw [eq,Scheme.Modules.Hom.add_app]
  change i.app U.val ((biprod.fst : D ⊞ P ⟶ D).app U.val a) + e.app U.val ((biprod.snd : D ⊞ P ⟶ P).app U.val a) - _ ∈ _
  rw [add_sub_cancel_left]
  exact he _

def enlargement (i : D ⟶ F) (e : P ⟶ F) :
    D ⟶ kernel (cokernel.π (biprod.desc i e)) :=
  kernel.lift _ i (by
    have h := congrArg (fun t => (biprod.inl : D ⟶ D ⊞ P) ≫ t)
      (cokernel.condition (biprod.desc i e))
    simpa only [← Category.assoc,biprod.inl_desc,comp_zero] using h)

lemma spanEpi [IsLocallyNoetherian X] (hd : CurveDuality p D)
    (hD : IsCoherent D) (hP : IsCoherent P) (hF : IsCoherent F)
    (hO : Subsingleton ((cohomology (X := X) ⊤ 1).obj (unit X)))
    (i : D ⟶ F) (e : P ⟶ F) (he : Function.Surjective (e.app ⊤))
    (hl : ∃ s : Γ(F,⊤), s ≠ 0)
    (hg : (∀ s : Γ(cokernel (biprod.desc i e),⊤), s = 0) → IsZero (cokernel (biprod.desc i e)))
    (hv : Subsingleton ((cohomology (X := X) ⊤ 1).obj (cokernel (enlargement i e))))
    (ht : ∀ g : cokernel (enlargement i e) ⟶ F, g = 0) : Epi (biprod.desc i e) := by
  let q := cokernel.π (biprod.desc i e)
  have hc := (SchemeFoundations.CoherentModules.coherent_kernel_cokernel
    (biprod.desc i e) (coherent_biprod hD hP) hF).2
  have hq : e ≫ q = 0 := by
    have h := congrArg (fun t => (biprod.inr : P ⟶ D ⊞ P) ≫ t)
      (cokernel.condition (biprod.desc i e))
    simpa only [← Category.assoc,biprod.inr_desc,comp_zero] using h
  have hk (s : Γ(F,⊤)) : q.app ⊤ s = 0 := by
    obtain ⟨y,rfl⟩ := he s
    exact congrArg (fun t => Scheme.Modules.Hom.app t ⊤ y) hq
  obtain ⟨s,hs⟩ := hl
  have hn := strictOfSection hd hO q hk s hs (enlargement i e)
  have hK := (SchemeFoundations.CoherentModules.coherent_kernel_cokernel q hF hc).1
  have h₁ := firstVanish hd hK (strictHom hd hD hK (enlargement i e) hn hv (fun g => by
    rw [← cancel_mono (kernel.ι q),ht (g ≫ kernel.ι q),zero_comp]))
  have hs : Function.Surjective (q.app ⊤) := (ModuleCat.epi_iff_surjective _).mp
    (sections_epi_of_kernel_vanishing q (ModuleCat.isZero_iff_subsingleton.mpr h₁))
  have hz := hg fun y => by
    obtain ⟨x,rfl⟩ := hs y
    exact hk x
  exact Abelian.epi_of_cokernel_π_eq_zero _ (hz.eq_of_tgt _ _)

attribute [local instance] HasFiniteBiproducts.of_hasFiniteProducts
lemma finiteEvaluation [IsLocallyNoetherian X] (p : X ⟶ Spec (.of k)) [IsProper p]
    (hF : IsCoherent F) :
    ∃ (P : X.Modules) (e : P ⟶ F), IsCoherent P ∧ Function.Surjective (e.app ⊤) ∧
      ∀ (U : X.Opens) (v : Γ(P,U)), e.app U v ∈ fromGlobal F U := by
  obtain ⟨t,_⟩ := ZCoh.degreeZero.2 p ⊤
  let H := sections ⊤ ⋙ baseScalars p ⊤
  have : Module.Finite k ((baseCohomology p ⊤ 0).obj F) := (ProperCoh.affineFiniteness p F hF 0).1
  have : Module.Finite k (H.obj F) := Module.Finite.equiv (t.app F).toLinearEquiv
  obtain ⟨n,s,hs⟩ := Module.Finite.exists_fin (R := k) (M := H.obj F)
  let B := fun _ : Fin n => unit X
  let e : biproduct B ⟶ F := biproduct.desc (fun j => unitSectionMap F (s j))
  have hi (j : Fin n) : biproduct.ι B j ≫ e = unitSectionMap F (s j) := biproduct.ι_desc _ _
  refine ⟨_,e,SchemeFoundations.FiniteTwistPresentations.biproduct_coherent B
    (fun _ => SchemeFoundations.CoherentModules.coherent_structure_sheaf _),?_,?_⟩
  · suffices Function.Surjective (H.map e).hom from this
    apply LinearMap.range_eq_top.mp
    rw [eq_top_iff,← hs]
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    refine ⟨(biproduct.ι B j).app ⊤ (1 : Γ(X,⊤)),?_⟩
    change (biproduct.ι B j ≫ e).app ⊤ (1 : Γ(X,⊤)) = _
    rw [hi,evalOne]
  · intro U v
    let N := fromGlobal F U
    let S := sections (X := X) U
    let q := ModuleCat.ofHom N.mkQ
    have hz : S.map e ≫ q = 0 := by
      apply (isColimitOfPreserves S (biproduct.isColimit B)).hom_ext
      intro j
      change S.map (biproduct.ι B j.as) ≫ (S.map e ≫ q) = S.map (biproduct.ι B j.as) ≫ 0
      rw [← Category.assoc,← Functor.map_comp,hi,comp_zero]
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro r
      change N.mkQ ((unitSectionMap F (s j.as)).app U r) = 0
      rw [unitSectionMap_app,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
      exact N.smul_mem _ (Submodule.subset_span ⟨s j.as,rfl⟩)
    exact (Submodule.Quotient.mk_eq_zero N).mp
      (congrArg (fun a : S.obj _ ⟶ _ => a.hom v) hz)

open private tensorRight tensorRightComp tensorRightCongr tensorRightUnit coherent_tensor_line from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SerreVanishingFiniteness
open SchemeFoundations.LineBundleSpecs (IsLineBundle dual)
open SchemeFoundations.LineBundles (dualEvaluation tensorSymmetry)

variable {M : X.Modules}

lemma vanishingOfNoSections [IsLocallyNoetherian X] (hd : CurveDuality p D)
    (hM : IsLineBundle M)
    (hs : ∀ s : Γ(SchemeFoundations.LineBundleSpecs.tensor D M,⊤), s = 0) :
    Subsingleton ((cohomology (X := X) ⊤ 1).obj (dual M)) := by
  obtain ⟨e,_,he⟩ := dualEvaluation X M hM
  let a := asIso e
  let T := CategoryTheory.Equivalence.mk (tensorRight M) (tensorRight (dual M))
    (tensorRightComp _ _ ≪≫ tensorRightCongr (tensorSymmetry M (dual M) ≪≫ a) ≪≫
      tensorRightUnit X).symm
    (tensorRightComp _ _ ≪≫ tensorRightCongr a ≪≫ tensorRightUnit X)
  apply firstVanish hd (SchemeFoundations.FiniteTwistPresentations.lineBundle_coherent _
    (SchemeFoundations.LineBundles.dualIsLineBundle X M hM))
  intro f
  apply T.functor.map_injective
  apply (cancel_epi a.inv).mp
  obtain ⟨s,hs₁⟩ := (sectionsBijective (T.functor.obj D)).surjective (a.inv ≫ T.functor.map f)
  obtain ⟨t,ht₁⟩ := (sectionsBijective (T.functor.obj D)).surjective (a.inv ≫ T.functor.map 0)
  exact hs₁.symm.trans ((congrArg _ ((hs s).trans (hs t).symm)).trans ht₁)

lemma sectionOfPencil [IsLocallyNoetherian X] (hd : CurveDuality p D)
    (hM : IsLineBundle M) (hu : cohomologyDimension p (unit X) 0 = 1)
    (hl : 3 ≤ cohomologyDimension p M 0)
    (b : unit X ⊞ unit X ⟶ M) [Epi b] (e : kernel b ≅ dual M) :
    ∃ s : Γ(SchemeFoundations.LineBundleSpecs.tensor D M,⊤), s ≠ 0 := by
  by_contra! h
  have hv := vanishingOfNoSections hd hM h
  have hb := sections_epi_of_kernel_vanishing b
    ((ModuleCat.isZero_iff_subsingleton.mpr hv).of_iso ((cohomology ⊤ 1).mapIso e))
  let H := sections ⊤ ⋙ baseScalars p ⊤
  obtain ⟨a,_⟩ := ZCoh.degreeZero.2 p ⊤
  have hr (N : X.Modules) : cohomologyDimension p N 0 = Module.finrank k (H.obj N) :=
    (a.app N).toLinearEquiv.finrank_eq
  rw [hr] at hu hl
  have : Module.Finite k (H.obj (unit X)) := Module.finite_of_finrank_pos (by omega)
  let A := H.obj (unit X)
  let l : (A × A) →ₗ[k] H.obj M :=
    ((H.map (biprod.inl ≫ b)).hom).coprod (H.map (biprod.inr ≫ b)).hom
  have hs : Function.Surjective l := by
    intro y
    have hh : Function.Surjective (H.map b).hom := (ModuleCat.epi_iff_surjective ((sections ⊤).map b)).mp hb
    obtain ⟨x,rfl⟩ := hh y
    refine ⟨((H.map biprod.fst).hom x,(H.map biprod.snd).hom x),?_⟩
    have eq : biprod.fst ≫ biprod.inl ≫ b + biprod.snd ≫ biprod.inr ≫ b = b := by
      rw [← Category.assoc,← Category.assoc,← Preadditive.add_comp,biprod.total,Category.id_comp]
    have eq' := congrArg (fun g => H.map g) eq
    simp only [Functor.map_add,Functor.map_comp] at eq'
    simp only [l,Functor.map_comp]
    exact congrArg (fun f : H.obj (unit X ⊞ unit X) ⟶ H.obj M => f.hom x) eq'
  have hle := LinearMap.finrank_le_finrank_of_surjective hs
  rw [Module.finrank_prod,show Module.finrank k A = 1 from hu] at hle
  omega

open SchemeFoundations.LineBundleSpecs (dual IsLineBundle restrictSection HomOn)
open private isIso_of_locally_app from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles

def contraction (f : unit X ⟶ M) : dual M ⟶ unit X :=
  ⟨{ app := fun U => ModuleCat.ofHom (X := (dual M).val.obj U) (Y := (unit X).val.obj U) (evaluateSection M (unit X) U.unop
          (f.app U.unop (1 : Γ(X,U.unop))))
     naturality := by
       intro U V j
       apply ModuleCat.hom_ext
       apply LinearMap.ext
       intro a
       have he : restrictSection j.unop (f.app U.unop (1 : Γ(X,U.unop))) =
           f.app V.unop (1 : Γ(X,V.unop)) := by
         have h := PresheafOfModules.naturality_apply f.val j (1 : Γ(X,U.unop))
         exact h.symm.trans (congrArg (f.app V.unop) (map_one (X.presheaf.map j).hom))
       have hr := evalRes j.unop (f.app U.unop (1 : Γ(X,U.unop)))
         (show Γ(dual M,U.unop) from a)
       rw [he] at hr
       exact hr.symm }⟩

lemma frameScalars {U : X.Opens} {s : Γ(M,U)} {a : HomOn M (unit X) U}
    (h : FrameOn M U s a) (f : unit X ⟶ M) :
    ∃ r : Γ(X,U), (∀ v : Γ(X,U), f.app U v = (v*r) • s) ∧
      ∀ t : Γ(dual M,U), (contraction f).app U t =
        r * (show Γ(X,U) from evaluateSection M (unit X) U s t) := by
  let y := f.app U (1 : Γ(X,U))
  let r : Γ(X,U) := a.val.apply (Over.mk (𝟙 U)) y
  have hr : r • s = y := by
    have he := (h (Over.mk (𝟙 U))).2 y
    change r • restrictSection (𝟙 U) s = y at he
    rwa [resId] at he
  refine ⟨r,fun v => ?_,fun t => ?_⟩
  · rw [mul_smul,hr]
    exact (congrArg (f.app U) (mul_one v).symm).trans (f.app_smul v (1 : Γ(X,U)))
  · change evaluateSection M (unit X) U y t = _
    rw [← hr]
    exact ((packHom M (unit X) U).symm t).map_smul (Over.mk (𝟙 U)) r s

lemma contractionComm (h : IsLineBundle M) (f g : unit X ⟶ M) :
    contraction f ≫ g = contraction g ≫ f := by
  apply localExt
  intro U x hx
  obtain ⟨V,hV,s,a,ha⟩ := existsFrame h x
  obtain ⟨W,hW,hxW,hw⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens
    (show x ∈ U ⊓ V from ⟨hx,hV⟩)
  refine ⟨⟨W,hW⟩,hw.trans inf_le_left,hxW,?_⟩
  have hb := restrictFrame ha (homOfLE (hw.trans inf_le_right))
  obtain ⟨r,hr,hf⟩ := frameScalars hb f
  obtain ⟨u,hu,hg⟩ := frameScalars hb g
  intro t
  change g.app W ((contraction f).app W t) = f.app W ((contraction g).app W t)
  rw [hf,hg,hu,hr]
  congr 1
  ac_rfl

lemma contractionBijective {f : unit X ⟶ M} {U : X.Opens}
    {s : Γ(M,U)} {a : HomOn M (unit X) U} (ha : FrameOn M U s a)
    (hf : Function.Bijective (f.app U)) : Function.Bijective ((contraction f).app U) := by
  obtain ⟨r,hr,he⟩ := frameScalars ha f
  obtain ⟨v,hv⟩ := hf.surjective s
  have hi : (show Γ(X,U) from v) * r = 1 := by
    apply hf.injective
    rw [mul_comm _ r]
    change f.app U (r • v) = _
    rw [Scheme.Modules.Hom.app_smul,hv,hr,one_mul]
  have hb : Function.Bijective (fun x : Γ(X,U) => r * x) := by
    refine ⟨fun x y hxy => ?_,fun y => ⟨(show Γ(X,U) from v)*y,?_⟩⟩
    · have e := congrArg (fun z => (show Γ(X,U) from v)*z) hxy
      simpa only [← mul_assoc,hi,one_mul] using e
    · dsimp only
      rw [← mul_assoc,mul_comm r,hi,one_mul]
  exact (funext he).symm ▸ hb.comp (frameEvaluation (N := unit X) ha)

variable (f g : unit X ⟶ M)

lemma pencilEquation : biprod.desc f g = biprod.fst ≫ f + biprod.snd ≫ g := by
  apply biprod.hom_ext' <;> simp [Preadditive.comp_add]

def relation (h : IsLineBundle M) : dual M ⟶ kernel (biprod.desc f g) :=
  kernel.lift _ (biprod.lift (contraction g) (-contraction f)) (by
    rw [pencilEquation,Preadditive.comp_add,← Category.assoc,← Category.assoc,
      biprod.lift_fst,biprod.lift_snd,Preadditive.neg_comp,contractionComm h g f,add_neg_cancel])

abbrev leftCoord := kernel.ι (biprod.desc f g) ≫ biprod.fst
abbrev rightCoord := kernel.ι (biprod.desc f g) ≫ biprod.snd

lemma coordsJoint (U : X.Opens) (x y : Γ(kernel (biprod.desc f g),U))
    (h₁ : (leftCoord f g).app U x = (leftCoord f g).app U y)
    (h₂ : (rightCoord f g).app U x = (rightCoord f g).app U y) : x = y := by
  let j := kernel.ι (biprod.desc f g)
  apply (ModuleCat.mono_iff_injective ((sections U).map j)).mp (by infer_instance)
  have e : j = leftCoord f g ≫ biprod.inl + rightCoord f g ≫ biprod.inr := by
    unfold leftCoord rightCoord
    rw [Category.assoc,Category.assoc,← Preadditive.comp_add,biprod.total,Category.comp_id]
  change j.app U x = j.app U y
  rw [e]
  exact congrArg₂ (· + ·) (congrArg ((biprod.inl : unit X ⟶ unit X ⊞ unit X).app U) h₁)
    (congrArg ((biprod.inr : unit X ⟶ unit X ⊞ unit X).app U) h₂)

lemma coordsEq (U : X.Opens) (x : Γ(kernel (biprod.desc f g),U)) :
    f.app U ((leftCoord f g).app U x) + g.app U ((rightCoord f g).app U x) = 0 := by
  have e : leftCoord f g ≫ f + rightCoord f g ≫ g = 0 := by
    unfold leftCoord rightCoord
    rw [Category.assoc,Category.assoc,← Preadditive.comp_add,← pencilEquation,kernel.condition]
  exact congrArg (fun b => Scheme.Modules.Hom.app b U x) e

def PencilCover : Prop :=
  ∀ x : X, ∃ U : X.Opens, x ∈ U ∧ ∀ V : X.Opens, V ≤ U →
    Function.Bijective (f.app V) ∨ Function.Bijective (g.app V)

lemma pencilKernel (h : IsLineBundle M) (hc : PencilCover f g) :
    Nonempty (kernel (biprod.desc f g) ≅ dual M) := by
  have : IsIso (relation f g h) := by
    apply isIso_of_locally_app
    intro x
    obtain ⟨U,hx,hu⟩ := hc x
    obtain ⟨V,hv,s,a,ha⟩ := existsFrame h x
    refine ⟨U ⊓ V,⟨hx,hv⟩,fun W hw => ?_⟩
    have ht := restrictFrame ha (homOfLE (hw.trans inf_le_right))
    apply (ConcreteCategory.isIso_iff_bijective _).mpr
    suffices ∃ b : kernel (biprod.desc f g) ⟶ unit X, Function.Injective (b.app W) ∧
        Function.Bijective ((relation f g h ≫ b).app W) by
      obtain ⟨b,hb,hc⟩ := this
      exact ⟨fun x y he => hc.injective (congrArg (b.app W) he),fun y => by
        obtain ⟨w,hw⟩ := hc.surjective (b.app W y)
        exact ⟨w,hb hw⟩⟩
    rcases hu W (hw.trans inf_le_left) with hf|hg
    · refine ⟨rightCoord f g,?_,?_⟩
      · intro y z he
        apply coordsJoint f g W y z _ he
        apply hf.injective
        have hy := coordsEq f g W y
        rw [he] at hy
        exact add_right_cancel (hy.trans (coordsEq f g W z).symm)
      · rw [relation,rightCoord,← Category.assoc,kernel.lift_ι,biprod.lift_snd]
        exact (Equiv.neg _).bijective.comp (contractionBijective ht hf)
    · refine ⟨leftCoord f g,?_,?_⟩
      · intro y z he
        apply coordsJoint f g W y z he
        apply hg.injective
        have hy := coordsEq f g W y
        rw [he] at hy
        exact add_left_cancel (hy.trans (coordsEq f g W z).symm)
      · rw [relation,leftCoord,← Category.assoc,kernel.lift_ι,biprod.lift_fst]
        exact contractionBijective ht hg
  exact ⟨(asIso (relation f g h)).symm⟩

lemma pencilEpi (hc : PencilCover f g) : Epi (biprod.desc f g) := by
  constructor
  intro N a b he
  apply localExt
  intro U x hx
  obtain ⟨V,hv,h⟩ := hc x
  obtain ⟨W,hW,hxW,hw⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens
    (show x ∈ U ⊓ V from ⟨hx,hv⟩)
  refine ⟨⟨W,hW⟩,hw.trans inf_le_left,hxW,?_⟩
  intro z
  rcases h W (hw.trans inf_le_right) with hf|hg
  · obtain ⟨y,rfl⟩ := hf.surjective z
    have e : f ≫ a = f ≫ b := by
      rw [← biprod.inl_desc f g,Category.assoc,Category.assoc,he]
    exact congrArg (fun t => Scheme.Modules.Hom.app t W y) e
  · obtain ⟨y,rfl⟩ := hg.surjective z
    have e : g ≫ a = g ≫ b := by
      rw [← biprod.inr_desc f g,Category.assoc,Category.assoc,he]
    exact congrArg (fun t => Scheme.Modules.Hom.app t W y) e

section

open Scheme.Modules (pushforward restrictAdjunction restrictFunctor)
open private isIso_of_locally_app from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles
open private globalHomEquiv from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ClosedImmersionAnnihilatorAdjunction
attribute [local instance] HasDerivedCategory.standard

variable {F G D : X.Modules} {V : X.Opens}

def Inside (F : X.Modules) (V : X.Opens) : Prop :=
  ∀ x : X, x ∉ V → ∃ U : X.Opens, x ∈ U ∧
    ∀ W : X.Opens, W ≤ U → Subsingleton Γ(F,W)

lemma supportedIso (h : Inside F V) : IsIso ((restrictAdjunction V.ι).unit.app F) := by
  apply isIso_of_locally_app
  intro x
  by_cases hx : x ∈ V
  · refine ⟨V,hx,fun W hw => ?_⟩
    rw [Scheme.Modules.restrictAdjunction_unit_app_app]
    have he : V.ι ''ᵁ (V.ι ⁻¹ᵁ W) = W := by
      rw [Scheme.Hom.image_preimage_eq_opensRange_inf]
      simpa using inf_eq_right.mpr hw
    have : IsIso (homOfLE (V.ι.image_preimage_le W)) := by
      exact (show IsIso (eqToHom he) from inferInstance)
    infer_instance
  · obtain ⟨U,hu,he⟩ := h x hx
    refine ⟨U,hu,fun W hw => ?_⟩
    rw [Scheme.Modules.restrictAdjunction_unit_app_app]
    have := he W hw
    have := he _ ((V.ι.image_preimage_le W).trans hw)
    apply (ConcreteCategory.isIso_iff_bijective _).mpr
    exact ⟨fun _ _ _ => (he W hw).elim _ _,fun y => ⟨0,(he _ ((V.ι.image_preimage_le W).trans hw)).elim _ _⟩⟩

lemma supportedZero (h : Inside F V) (hv : IsAffineOpen V) [F.IsQuasicoherent]
    (hz : ∀ s : Γ(F,⊤), s = 0) : IsZero F := by
  have := supportedIso h
  let e := asIso ((restrictAdjunction V.ι).unit.app F)
  let M := F.restrict V.ι
  have : IsAffine V.toScheme := hv
  have he : IsZero M := by
    apply (IsZero.iff_id_eq_zero _).mpr
    apply (globalHomEquiv M M).injective
    let ha := isAffineOpen_top V.toScheme
    apply chartExt ⊤ ha.fromSpec ⊤ (by rw [Scheme.Hom.image_top_eq_opensRange,ha.opensRange_fromSpec])
    intro s
    have hb := (ConcreteCategory.bijective_of_isIso ((sections ⊤).map e.inv)).injective
    have hs : ∀ t : Γ(M,⊤), t = 0 := fun t =>
      hb ((hz (e.inv.app ⊤ t)).trans (map_zero ((sections ⊤).map e.inv).hom).symm)
    exact (hs _).trans (hs _).symm
  exact ((pushforward V.ι).map_isZero he).of_iso e

variable {p : X ⟶ Spec (.of k)}

lemma supportedH1 [IsProper p] (h : Inside F V) (hv : IsAffineOpen V)
    [F.IsQuasicoherent] : Subsingleton ((cohomology (X := X) ⊤ 1).obj F) := by
  have : IsAffine V.toScheme := hv
  have : IsAffineHom V.ι := IsAffineHom.of_comp V.ι p
  have := supportedIso h
  let e := asIso ((restrictAdjunction V.ι).unit.app F)
  let M := F.restrict V.ι
  obtain ⟨T,hT⟩ := ZCoh.affineComparison V.ι ⊤
  have he := hT M inferInstance 1
  let r := (Specs.SchemeFoundations.AcyclicPushforwardCohomology.rowEdgeValue V.ι ⊤ T 1).app M
  have hv := ModuleCat.isZero_iff_subsingleton.mp (ZCoh.acyclicity.1 V.toScheme M 1 (by decide))
  have hz : IsZero ((cohomology (X := X) ⊤ 1).obj ((pushforward V.ι).obj M)) :=
    IsZero.of_iso (ModuleCat.isZero_iff_subsingleton.mpr hv) (asIso r)
  exact ModuleCat.isZero_iff_subsingleton.mp (hz.of_iso ((cohomology ⊤ 1).mapIso e))

open SchemeFoundations.LineBundleSpecs (dual IsLineBundle)
open SchemeFoundations.LineBundles (tensorRestrictIso tensorIso tensorUnitRight dualEvaluation tensorSymmetry)
open private tensorRight tensorRightComp tensorRightCongr tensorRightUnit coherent_tensor_line from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SerreVanishingFiniteness
variable {M : X.Modules}

lemma insideTwist (h : Inside F V) (hM : IsLineBundle M) :
    Inside (SchemeFoundations.LineBundleSpecs.tensor F M) V := by
  intro x hx
  obtain ⟨U,hu,hs⟩ := h x hx
  obtain ⟨W,hw,⟨a⟩⟩ := hM x
  refine ⟨U ⊓ W,⟨hu,hw⟩,fun Y hy => ?_⟩
  let e := tensorRestrictIso W.ι F M ≪≫ tensorIso (Iso.refl _) a ≪≫ tensorUnitRight _
  have eq : W.ι ''ᵁ (W.ι ⁻¹ᵁ Y) = Y := by
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf]
    simpa using inf_eq_right.mpr (hy.trans inf_le_right : Y ≤ W)
  have hz : Subsingleton Γ(F,W.ι ''ᵁ (W.ι ⁻¹ᵁ Y)) := hs _ (eq.le.trans (hy.trans inf_le_left))
  suffices Subsingleton Γ(SchemeFoundations.LineBundleSpecs.tensor F M,W.ι ''ᵁ (W.ι ⁻¹ᵁ Y)) by
    rwa [eq] at this
  have hi := (ConcreteCategory.bijective_of_isIso ((sections (W.ι ⁻¹ᵁ Y)).map e.hom)).injective
  exact ⟨fun z t => hi (hz.elim _ _)⟩

lemma supportedHom [IsLocallyNoetherian X] [IsProper p] (hd : CurveDuality p D)
    (h : Inside F V) (hv : IsAffineOpen V) (hF : IsCoherent F) (hM : IsLineBundle M)
    (f : F ⟶ SchemeFoundations.LineBundleSpecs.tensor D M) : f = 0 := by
  obtain ⟨e,_,he⟩ := dualEvaluation X M hM
  let a := asIso e
  let T := CategoryTheory.Equivalence.mk (tensorRight M) (tensorRight (dual M))
    (tensorRightComp _ _ ≪≫ tensorRightCongr (tensorSymmetry M (dual M) ≪≫ a) ≪≫
      tensorRightUnit X).symm
    (tensorRightComp _ _ ≪≫ tensorRightCongr a ≪≫ tensorRightUnit X)
  have hl := SchemeFoundations.LineBundles.dualIsLineBundle X M hM
  have hc := coherent_tensor_line hF hl
  have := coherent_isQuasicoherent hc
  have hz := supportedH1 (p := p) (insideTwist h hl) hv
  apply T.inverse.map_injective
  apply (cancel_mono (T.unitIso.inv.app D)).mp
  exact (homVanish hd hc hz _).trans (homVanish hd hc hz _).symm

lemma insideOfSurj [IsLocallyNoetherian X] (i : D ⟶ F) (hD : IsCoherent D)
    (hF : IsCoherent F) (h : ∀ x : X, x ∉ V → ∃ U : X.Opens, x ∈ U ∧
      ∀ W : X.affineOpens, W.val ≤ U → Function.Surjective (i.app W.val)) :
    Inside (cokernel i) V := by
  have := coherent_isQuasicoherent hF
  have := coherent_isQuasicoherent (SchemeFoundations.CoherentModules.coherent_kernel_cokernel i hD hF).2
  intro x hx
  obtain ⟨U,hu,hs⟩ := h x hx
  refine ⟨U,hu,fun W hw => subsingleton_of_forall_eq 0 ?_⟩
  intro z
  apply (cokernel i).isSheaf.section_ext
  intro y hy
  obtain ⟨T,hT,hyT,ht⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens hy
  refine ⟨T,ht,hyT,?_⟩
  have hv (a : Γ(cokernel i,T)) : a = 0 := by
    obtain ⟨v,rfl⟩ := affine_sections_surjective hT (cokernel.π i) a
    obtain ⟨w,rfl⟩ := hs ⟨T,hT⟩ (ht.trans hw) v
    exact congrArg (fun t => Scheme.Modules.Hom.app t T w) (cokernel.condition i)
  exact (hv _).trans (hv _).symm
open SchemeFoundations.LineBundleSpecs (tensorSection tensorToSheaf)
open SchemeFoundations.LineBundles (tensorMap tensorMap_section tensor_hom_ext tensorUnitRight tensorRestrictIso)
open private tensorRestrictIso_inv_section from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles
open private tensorUnitRight_section from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SectionDenominators
variable {D M : X.Modules}

abbrev twist (D M : X.Modules) := SchemeFoundations.LineBundleSpecs.tensor D M

def times (D : X.Modules) (s : unit X ⟶ M) : D ⟶ twist D M :=
  (tensorUnitRight D).inv ≫ tensorMap (𝟙 D) s

lemma timesApp (s : unit X ⟶ M) (U : X.Opens) (v : Γ(D,U)) :
    (times D s).app U v = tensorSection D M U v (s.app U (1 : Γ(X,U))) := by
  have he : (tensorUnitRight D).inv.app U v = tensorSection D (unit X) U v (1 : Γ(X,U)) := by
    apply (ConcreteCategory.bijective_of_isIso ((sections U).map (tensorUnitRight D).hom)).injective
    change ((tensorUnitRight D).inv ≫ (tensorUnitRight D).hom).app U v =
      (tensorUnitRight D).hom.app U _
    rw [Iso.inv_hom_id,tensorUnitRight_section,one_smul]
    rfl
  rw [times,Scheme.Modules.Hom.comp_app,ConcreteCategory.comp_apply,he,tensorMap_section]
  rfl

lemma timesOn (s : unit X ⟶ M) (U : X.Opens)
    (h : ∀ W : X.Opens, W ≤ U → Function.Bijective (s.app W)) :
    Function.Bijective ((times D s).app U) := by
  let R := Scheme.Modules.restrictFunctor U.ι
  have hi : IsIso (R.map s) := by
    apply Scheme.Modules.Hom.isIso_iff_isIso_app.mpr
    intro W
    apply (ConcreteCategory.isIso_iff_bijective _).mpr
    exact h (U.ι ''ᵁ W) (by simpa using U.ι.image_le_opensRange W)
  let e := tensorRestrictIso U.ι D (unit X)
  let d := tensorRestrictIso U.ι D M
  have he : e.inv ≫ R.map (tensorMap (𝟙 D) s) =
      tensorMap (𝟙 (D.restrict U.ι)) (R.map s) ≫ d.inv := by
    apply tensor_hom_ext
    intro W a b
    have h₁ := tensorRestrictIso_inv_section U.ι D (unit X) W a b
    have h₂ := tensorMap_section (𝟙 D) s (U.ι ''ᵁ W) a b
    have h₃ := tensorMap_section (𝟙 (D.restrict U.ι)) (R.map s) W a b
    have h₄ := tensorRestrictIso_inv_section U.ι D M W a (s.app (U.ι ''ᵁ W) b)
    exact ((congrArg ((tensorMap (𝟙 D) s).app (U.ι ''ᵁ W)) h₁).trans h₂).trans
      ((congrArg (d.inv.app W) h₃).trans h₄).symm
  have : IsIso (tensorMap (𝟙 (D.restrict U.ι)) (R.map s)) :=
    inferInstanceAs (IsIso (SchemeFoundations.LineBundles.tensorIso (Iso.refl _) (asIso (R.map s))).hom)
  have : IsIso (R.map (tensorMap (𝟙 D) s)) := by
    have : IsIso (e.inv ≫ R.map (tensorMap (𝟙 D) s)) := by rw [he]; infer_instance
    exact IsIso.of_isIso_comp_left e.inv _
  have : IsIso (R.map (times D s)) := by rw [times,Functor.map_comp]; infer_instance
  have hb : Function.Bijective ((times D s).app (U.ι ''ᵁ ⊤)) :=
    ConcreteCategory.bijective_of_isIso ((sections ⊤).map (R.map (times D s)))
  rw [Scheme.Hom.image_top_eq_opensRange] at hb
  rwa [Scheme.Opens.opensRange_ι] at hb

lemma timesIdeal (s : unit X ⟶ M) (U : X.Opens) (I : Ideal Γ(X,U))
    (hs : s.app U (1 : Γ(X,U)) ∈ I • (⊤ : Submodule Γ(X,U) Γ(M,U))) (v : Γ(D,U)) :
    (times D s).app U v ∈ I • (⊤ : Submodule Γ(X,U) Γ(twist D M,U)) := by
  let l : Γ(M,U) →ₗ[Γ(X,U)] Γ(twist D M,U) :=
    ((tensorToSheaf D M).app (.op U)).hom.comp (TensorProduct.mk Γ(X,U) Γ(D,U) Γ(M,U) v)
  rw [timesApp]
  have h := Submodule.mem_map_of_mem (f := l) hs
  rw [Submodule.map_smul''] at h
  exact (Submodule.smul_mono (le_refl I) le_top) h

open SchemeFoundations.LineBundleSpecs (IsLineBundle nonvanishing restrictSection germInFiber)
open SchemeFoundations.LineBundles (nonvanishingFiber nonvanishingTrivializes)
open private unitSectionMap unitSectionMap_app isIso_sectionMap_iff sectionsVanishingAt from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles
variable {M : X.Modules}

lemma sectionFrame (s : Γ(M,⊤)) (U : X.Opens) (h : U ≤ nonvanishing s) :
    Function.Bijective ((unitSectionMap M s).app U) := by
  have ht := (isIso_sectionMap_iff _).mp (nonvanishingTrivializes X M ⊤ s le_top) U h
  have he : (fun r : Γ(X,U) => (unitSectionMap M s).app U r) =
      fun r : Γ(X,U) => r • restrictSection (homOfLE h)
        (restrictSection (homOfLE (le_top : nonvanishing s ≤ ⊤)) s) := by
    funext r
    rw [unitSectionMap_app,resComp]
    rfl
  exact (congrArg Function.Bijective he).mpr ht

lemma pencilOfSections (s t : Γ(M,⊤)) (h : nonvanishing s ⊔ nonvanishing t = ⊤) :
    PencilCover (unitSectionMap M s) (unitSectionMap M t) := by
  intro x
  rcases (show x ∈ nonvanishing s ∨ x ∈ nonvanishing t from h.ge (show x ∈ (⊤ : X.Opens) from trivial))
    with hx|hx
  · exact ⟨_,hx,fun U hu => Or.inl (sectionFrame s U hu)⟩
  · exact ⟨_,hx,fun U hu => Or.inr (sectionFrame t U hu)⟩

lemma scalarMod [IsAlgClosed k] (p : X ⟶ Spec (.of k)) [LocallyOfFiniteType p]
    (U : X.affineOpens) (I : Ideal Γ(X,U.val)) (hI : I.IsMaximal) (a : Γ(X,U.val)) :
    ∃ r : Γ(X,⊤), a - res U.val r ∈ I := by
  let R := CommRingCat.of k
  let g := (Scheme.ΓSpecIso R).inv ≫ p.appLE ⊤ U.val le_top
  let := g.hom.toAlgebra
  have : Algebra.FiniteType k Γ(X,U.val) := show g.hom.FiniteType from
    (p.finiteType_appLE (isAffineOpen_top _) U.property le_top).comp
      (Scheme.ΓSpecIso R).symm.commRingCatIsoToRingEquiv.finite.finiteType
  obtain ⟨c,hc⟩ := (SchemeFoundations.WeakNullstellensatz.maximal_quotient_algebraMap_bijective
    k Γ(X,U.val) I hI).surjective (Ideal.Quotient.mk I a)
  refine ⟨((Scheme.ΓSpecIso R).inv ≫ p.appTop) c,?_⟩
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  rw [map_sub,sub_eq_zero]
  exact hc.symm

lemma subtractSection (hM : IsLineBundle M) (s t : Γ(M,⊤))
    (h : nonvanishing s ⊔ nonvanishing t = ⊤) (r : Γ(X,⊤)) (x : X)
    (hx : x ∉ nonvanishing s) : x ∈ nonvanishing (t - r • s) := by
  have ht : x ∈ nonvanishing t :=
    Or.resolve_left (show x ∈ nonvanishing s ∨ x ∈ nonvanishing t from h.ge
      (show x ∈ (⊤ : X.Opens) from trivial)) hx
  let N := (sectionsVanishingAt M x).obj (.op ⊤)
  have hs : s ∈ N := fun h' => not_not.mp fun e =>
    hx ((nonvanishingFiber X M hM ⊤ s x h').mpr e)
  by_contra hn
  have hd : t - r • s ∈ N := fun h' => not_not.mp fun e =>
    hn ((nonvanishingFiber X M hM ⊤ _ x h').mpr e)
  have hv : t ∈ N := sub_add_cancel t (r • s) ▸ N.add_mem hd (N.smul_mem r hs)
  exact (nonvanishingFiber X M hM ⊤ t x trivial).mp ht (hv trivial)

def CutOn (M : X.Modules) (U : X.affineOpens) : Prop :=
  ∀ I : Ideal Γ(X,U.val), I.IsMaximal →
    ∃ (s : unit X ⟶ M) (V : X.Opens), IsAffineOpen V ∧
      s.app U.val (1 : Γ(X,U.val)) ∈ I • (⊤ : Submodule Γ(X,U.val) Γ(M,U.val)) ∧
      ∀ x : X, x ∉ V → ∃ W : X.Opens, x ∈ W ∧
        ∀ T : X.Opens, T ≤ W → Function.Bijective (s.app T)

lemma cutOnFrame [IsAlgClosed k] (p : X ⟶ Spec (.of k)) [LocallyOfFiniteType p]
    (hM : IsLineBundle M) (s t : Γ(M,⊤)) (h : nonvanishing s ⊔ nonvanishing t = ⊤)
    (hs : IsAffineOpen (nonvanishing s)) (U : X.affineOpens) (hu : U.val ≤ nonvanishing s) :
    CutOn M U := by
  intro I hI
  obtain ⟨a,ha⟩ := (sectionFrame s U.val hu).surjective (restrictSection U.val.leTop t)
  obtain ⟨r,hr⟩ := scalarMod p U I hI a
  refine ⟨unitSectionMap M (t - r • s),_,hs,?_,fun x hx =>
    ⟨_,subtractSection hM s t h r x hx,sectionFrame _⟩⟩
  rw [unitSectionMap_app,one_smul]
  change M.presheaf.map U.val.leTop.op (t - r • s) ∈ _
  rw [map_sub,M.map_smul]
  rw [unitSectionMap_app] at ha
  change (show Γ(X,U.val) from a) • M.presheaf.map U.val.leTop.op s = M.presheaf.map U.val.leTop.op t at ha
  rw [← ha,← sub_smul]
  exact Submodule.smul_mem_smul hr Submodule.mem_top

def AffineCuts (M : X.Modules) : Prop :=
  ∀ W : X.Opens, ∀ x ∈ W, ∃ U : X.affineOpens, U.val ≤ W ∧ x ∈ U.val ∧ CutOn M U

lemma cutsOfPair [IsAlgClosed k] (p : X ⟶ Spec (.of k)) [LocallyOfFiniteType p]
    (hM : IsLineBundle M) (s t : Γ(M,⊤)) (hs : IsAffineOpen (nonvanishing s))
    (ht : IsAffineOpen (nonvanishing t)) (h : nonvanishing s ⊔ nonvanishing t = ⊤) :
    AffineCuts M := by
  intro W x hx
  have aux (a b : Γ(M,⊤)) (ha : IsAffineOpen (nonvanishing a))
      (hh : nonvanishing a ⊔ nonvanishing b = ⊤) (hy : x ∈ nonvanishing a) :
      ∃ U : X.affineOpens, U.val ≤ W ∧ x ∈ U.val ∧ CutOn M U := by
    obtain ⟨U,hu,hxU,hU⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens
      (show x ∈ W ⊓ nonvanishing a from ⟨hx,hy⟩)
    exact ⟨⟨U,hu⟩,hU.trans inf_le_left,hxU,cutOnFrame p hM a b hh ha _ (hU.trans inf_le_right)⟩
  exact Or.elim (show x ∈ nonvanishing s ∨ x ∈ nonvanishing t from
    h.ge (show x ∈ (⊤ : X.Opens) from trivial))
    (aux s t hs h) (aux t s ht ((sup_comm _ _).trans h))

lemma generationByAffineCuts [IsLocallyNoetherian X] [IsProper p] (hd : CurveDuality p D)
    (hD : IsCoherent D) (hM : IsLineBundle M)
    (hO : Subsingleton ((cohomology (X := X) ⊤ 1).obj (unit X)))
    (hl : ∃ s : Γ(twist D M,⊤), s ≠ 0)
    (cuts : AffineCuts M) : GloballyGenerated (twist D M) := by
  let F := twist D M
  have hF : IsCoherent F := coherent_tensor_line hD hM
  obtain ⟨P,e,hP,he,hle⟩ := finiteEvaluation p hF
  apply nakayamaGeneration (D := D) hF
  intro Y y hy
  obtain ⟨U,hU,hyU,cut⟩ := cuts Y y hy
  refine ⟨U,hU,hyU,?_⟩
  intro I hI
  obtain ⟨s,V,hV,hp,ha⟩ := cut I hI
  let i := times D s
  refine ⟨i,timesIdeal s _ _ hp,?_⟩
  let b := biprod.desc i e
  let q := cokernel.π b
  have hb := coherent_biprod hD hP
  have hc := (SchemeFoundations.CoherentModules.coherent_kernel_cokernel b hb hF).2
  have hK := (SchemeFoundations.CoherentModules.coherent_kernel_cokernel q hF hc).1
  have hQ := (SchemeFoundations.CoherentModules.coherent_kernel_cokernel (enlargement i e) hD hK).2
  have hq : Inside (cokernel b) V := by
    apply insideOfSurj _ hb hF
    intro x hx
    obtain ⟨W,hw,h⟩ := ha x hx
    refine ⟨W,hw,fun T ht z => ?_⟩
    obtain ⟨w,hw⟩ := (timesOn (D := D) s T.val (fun Y hy => h Y (hy.trans ht))).surjective z
    refine ⟨(biprod.inl : D ⟶ D ⊞ P).app T.val w,?_⟩
    change (biprod.inl ≫ biprod.desc i e).app T.val w = _
    rw [biprod.inl_desc]
    exact hw
  have hk : Inside (cokernel (enlargement i e)) V := by
    apply insideOfSurj _ hD hK
    intro x hx
    obtain ⟨W,hw,h⟩ := ha x hx
    refine ⟨W,hw,fun T ht z => ?_⟩
    obtain ⟨w,hw⟩ := (timesOn (D := D) s T.val (fun Y hy => h Y (hy.trans ht))).surjective
      ((kernel.ι q).app T.val z)
    refine ⟨w,?_⟩
    apply (ModuleCat.mono_iff_injective ((sections T.val).map (kernel.ι q))).mp (by infer_instance)
    change (enlargement i e ≫ kernel.ι (cokernel.π (biprod.desc i e))).app T.val w = _
    rw [enlargement,kernel.lift_ι]
    exact hw
  have := coherent_isQuasicoherent hc
  have := coherent_isQuasicoherent hQ
  have := spanEpi hd hD hP hF hO i e he hl (supportedZero hq hV)
    (supportedH1 (p := p) hk hV) (supportedHom hd hk hV hQ hM)
  exact spanOfEpi hD hP hF i e U (hle _)

end
section

open SchemeFoundations.LineBundleSpecs (IsLineBundle nonvanishing)
open SchemeFoundations.LineBundles (nonvanishingFiber)
open private sectionsVanishingAt from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles
open private finiteComplement from MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.ModelVanishing
open TopologicalSpace
variable {M : X.Modules} (p : X ⟶ Spec (.of k))

def AffineSystem (p : X ⟶ Spec (.of k)) (M : X.Modules) : Prop :=
  ∃ W : Submodule k (global p M),
    (∀ s ∈ W, IsAffineOpen (nonvanishing (show Γ(M,⊤) from s))) ∧
    ∀ x : X, ∃ s ∈ W, x ∈ nonvanishing (show Γ(M,⊤) from s)

lemma avoid [Infinite k] (hM : IsLineBundle M) (h : AffineSystem p M)
    (S : Set X) (hs : S.Finite) :
    ∃ s : Γ(M,⊤), IsAffineOpen (nonvanishing s) ∧ S ⊆ nonvanishing s := by
  obtain ⟨W,ha,hb⟩ := h
  let N (x : X) : Submodule k (global p M) :=
    { carrier := fun s => (show Γ(M,⊤) from s) ∈ (sectionsVanishingAt M x).obj (.op ⊤)
      zero_mem' := ((sectionsVanishingAt M x).obj (.op ⊤)).zero_mem
      add_mem' := fun h₁ h₂ => ((sectionsVanishingAt M x).obj (.op ⊤)).add_mem h₁ h₂
      smul_mem' := fun r s h => by
        change (show Γ(M,⊤) from r • s) ∈ (sectionsVanishingAt M x).obj (.op ⊤)
        have he := scalar p M r s
        exact (show (fun t : global p M => (show Γ(M,⊤) from t) ∈
          (sectionsVanishingAt M x).obj (.op ⊤)) (r • s) from he.symm ▸
            ((sectionsVanishingAt M x).obj (.op ⊤)).smul_mem
              (show Γ(X,⊤) from ((Scheme.ΓSpecIso (.of k)).inv ≫ p.appTop) r) h) }
  have hiff (x : X) (s : global p M) : s ∉ N x ↔ x ∈ nonvanishing (show Γ(M,⊤) from s) := by
    rw [nonvanishingFiber X M hM ⊤ _ x trivial]
    exact ⟨fun a b => a (fun _ => b),fun a b => a (b trivial)⟩
  let := hs.fintype
  let T (x : S) := (N x.val).comap W.subtype
  have hn (x : S) : T x ≠ ⊤ := by
    obtain ⟨s,hw,hx⟩ := hb x.val
    intro he
    have hm : (⟨s,hw⟩ : W) ∈ T x := he.symm ▸ Submodule.mem_top
    exact (hiff x.val s).mpr hx hm
  obtain ⟨s,ht⟩ := Submodule.exists_forall_notMem_of_forall_ne_top T hn
  exact ⟨s.val,ha _ s.property,fun x hx => (hiff x s.val).mp (ht ⟨x,hx⟩)⟩

lemma pair [Infinite k] [NoetherianSpace X] (hM : IsLineBundle M) (h : AffineSystem p M)
    (hd : schemeDimension X ≤ 1) :
    ∃ s t : Γ(M,⊤), IsAffineOpen (nonvanishing s) ∧ IsAffineOpen (nonvanishing t) ∧
      nonvanishing s ⊔ nonvanishing t = ⊤ := by
  let C := irreducibleComponents X
  have hC : C.Finite := NoetherianSpace.finite_irreducibleComponents
  choose a ha using fun c : C => c.property.1.1
  obtain ⟨s,hs,hcov⟩ := avoid p hM h (Set.range a) (by let := hC.fintype; exact Set.finite_range _)
  have hfin := finiteComplement hd (nonvanishing s : Set X)ᶜ
    (nonvanishing s).isOpen.isClosed_compl (fun c hc hsub =>
      hsub (ha ⟨c,hc⟩) (hcov (Set.mem_range_self _)))
  obtain ⟨t,ht,hcov'⟩ := avoid p hM h _ hfin
  refine ⟨s,t,hs,ht,top_unique fun x _ => ?_⟩
  exact or_iff_not_imp_left.mpr (fun hx => hcov' hx)
open Specs.SchemeFoundations.ProjTwistingLine (TwistingData GeneratedInDegreeOne LocalDegreeOne
  standardOpen standardOpen_le chartRatio twisting)
open Specs.SchemeFoundations.RelativeProj (Gluing QCGradedAlgebra relativeProj)
open SchemeFoundations.LineBundleSpecs (nonvanishing IsLineBundle)
open SchemeFoundations.ReesImageIdealTwisting (standardOpenAffine)
open private cover_pullbackOpen sections_add sections_smul from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProjTautologicalQuotient
open private nonvanishing_criterion nonvanishing_iso from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles
open private pullSection_nonvanishing from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.FinitePullbackAmple
open private pullSection_smul from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RepresentableProjectivePoints
open Specs.SchemeFoundations.RepresentableProjectivePoints (pullSection)
open Specs.SchemeFoundations.BlowupOfIdeal

def CoverSections {S : Scheme.{u}} (b : X ⟶ S) (M : X.Modules) : Prop :=
  ∃ (I : Type u) (_ : Nonempty I) (s : I → Γ(M,⊤)),
    (∀ i j, ∃ l, s l = s i + s j) ∧
    (∀ (a : Γ(S,⊤)) i, ∃ l, s l = b.appTop a • s i) ∧
    (∀ i, IsAffineOpen (nonvanishing (s i))) ∧
    ∀ x : X, ∃ i, x ∈ nonvanishing (s i)

lemma projCover {S : Scheme.{u}} [IsAffine S] (A : QCGradedAlgebra S)
    (hA : GeneratedInDegreeOne A)
    (N : (relativeProj S A).left.Modules) (hN : IsLineBundle N)
    (e : Specs.SchemeFoundations.ProjTwistingLine.twisting S A ≅ N) : CoverSections (relativeProj S A).hom N := by
  obtain ⟨hL,G,_,⟨T⟩⟩ := SchemeFoundations.ProjTwistingLine.construction S A hA
  let U : S.affineOpens := ⟨⊤,isAffineOpen_top _⟩
  let s : LocalDegreeOne A U → Γ(Specs.SchemeFoundations.ProjTwistingLine.twisting S A,⊤) := T.sections U
  have hc (x : (relativeProj S A).left) : ∃ i, x ∈ standardOpen G U i :=
    TopologicalSpace.Opens.mem_iSup.mp (cover_pullbackOpen G hA U (show x ∈
      Specs.SchemeFoundations.ProjTwistingLine.pullbackOpen A U from trivial))
  have he (i : LocalDegreeOne A U) : nonvanishing (e.hom.app ⊤ (s i)) = standardOpen G U i := by
    refine Eq.trans (nonvanishing_iso hL hN e (s i)) ?_
    ext x
    obtain ⟨j,hj⟩ := hc x
    have hh := nonvanishing_criterion hL (s i) _ (T.isFrame U j) le_top le_rfl
      (chartRatio G U j i) (by
        rw [SchemeFoundations.LineBundles.restrictSection_self]
        exact T.value U j i) x hj
    rw [ratioDomain] at hh
    exact hh.trans (and_iff_right hj)
  refine ⟨LocalDegreeOne A U, inferInstance,fun i => e.hom.app ⊤ (s i),fun i j => ⟨i+j,?_⟩,fun a i => ⟨a • i,?_⟩,
    fun i => (he i).symm ▸ standardOpenAffine G U i,fun x => ?_⟩
  · have h : s (i+j) = s i + s j := sections_add G T hA U i j
    refine (congrArg (e.hom.app ⊤) h).trans ?_
    exact (e.hom.val.app (.op ⊤)).hom.map_add _ _
  · have h : s (a • i) = (relativeProj S A).hom.appTop a • s i := sections_smul G T hA U a i
    exact (congrArg (e.hom.app ⊤) h).trans (e.hom.app_smul _ _)
  · obtain ⟨i,hi⟩ := hc x
    exact ⟨i,(he i).symm ▸ hi⟩

open Specs.SchemeFoundations.SmoothCenterBlowupCharts (idealModule)

lemma idealCover (S : Scheme.{u}) [IsAffine S] (J : S.IdealSheafData) :
    let b := blowup S J
    CoverSections b.hom (idealModule (imageIdeal J b.hom)) := by
  obtain ⟨M,hM,⟨e⟩⟩ := Blowup.exceptional.2.2 S J
  dsimp only
  rw [hM]
  have hA := SchemeFoundations.SmoothCenterExceptionalDivisor.reesGeneratedInDegreeOne M
  have ht := (SchemeFoundations.ProjTwistingLine.construction _ M.algebra hA).1
  apply projCover M.algebra hA _ _ e
  intro x
  obtain ⟨U,hx,⟨a⟩⟩ := ht x
  exact ⟨U,hx,⟨(Scheme.Modules.restrictFunctor U.ι).mapIso e.symm ≪≫ a⟩⟩

lemma fibreSystem (A : CommRingCat.{u}) [IsLocalRing A] : AffineSystem (E A).hom (L A) := by
  have := closedFibre A
  obtain ⟨I,hn,s,ha,hm,hv,hc⟩ := idealCover (Spec A) (center A)
  let f := (Scheme.ΓSpecIso A).inv ≫ (B A).hom.appTop
  let g := (Scheme.ΓSpecIso (CommRingCat.of (ResidueField A))).inv ≫ (E A).hom.appTop
  have eq : f ≫ (inc A).appTop = CommRingCat.ofHom (residue A) ≫ g := by
    have hc : inc A ≫ (B A).hom = (E A).hom ≫ point A := pullback.condition
    unfold point at hc
    unfold f g
    rw [Category.assoc,← Scheme.Hom.comp_appTop,hc,Scheme.Hom.comp_appTop,
      ← Category.assoc,← Scheme.ΓSpecIso_inv_naturality,Category.assoc]
  have he (x : A) : (inc A).appTop (f x) = g (residue A x) :=
    congrArg (fun k : A ⟶ Γ((E A).left,⊤) => k x) eq
  let t : I → global (E A).hom (L A) := fun i => pullSection (inc A) (s i)
  have mult (r : ResidueField A) (i : I) : ∃ j, t j = r • t i := by
    obtain ⟨x,rfl⟩ := residue_surjective r
    obtain ⟨j,hj⟩ := hm ((Scheme.ΓSpecIso A).inv x) i
    refine ⟨j,Eq.trans ?_ (scalar (E A).hom (L A) _ (t i)).symm⟩
    change pullSection (inc A) (s j) = _
    rw [hj,pullSection_smul]
    change (inc A).appTop (f x) • (show Γ(L A,⊤) from t i) = _
    rw [he]
  let W : Submodule (ResidueField A) (global (E A).hom (L A)) :=
    { carrier := Set.range t
      zero_mem' := by simpa using mult 0 hn.some
      add_mem' := by
        rintro _ _ ⟨i,rfl⟩ ⟨j,rfl⟩
        obtain ⟨l,hl⟩ := ha i j
        refine ⟨l,?_⟩
        unfold t
        rw [hl]
        exact map_add ((((Scheme.Modules.pullbackPushforwardAdjunction (inc A)).unit.app _).val.app (.op ⊤)).hom) _ _
      smul_mem' := by
        rintro r _ ⟨i,rfl⟩
        exact mult r i }
  refine ⟨W,?_,?_⟩
  · rintro _ ⟨i,rfl⟩
    change IsAffineOpen (nonvanishing (pullSection (inc A) (s i)))
    rw [pullSection_nonvanishing _ (exceptionalLine A)]
    exact (hv i).preimage _
  · intro x
    obtain ⟨i,hi⟩ := hc (inc A x)
    refine ⟨t i,⟨i,rfl⟩,?_⟩
    change x ∈ nonvanishing (pullSection (inc A) (s i))
    rw [pullSection_nonvanishing _ (exceptionalLine A)]
    exact hi

lemma fibreDimension (A : CommRingCat.{u}) [IsLocalRing A] [IsDomain A] [IsNoetherianRing A]
    (hd : ringDimension A = 2) (hs : SurfacePresentation (Spec A))
    (hm : IsModification (B A).hom) : schemeDimension (E A).left ≤ 1 := by
  have := closedFibre A
  let b := (B A).hom
  let y := closedPoint A
  let j := b.fiberι y
  have hr (x : (E A).left) : inc A x ∈ Set.range j := by
    rw [show j = b.fiberι y from rfl,b.range_fiberι]
    change b (inc A x) = y
    have he : inc A ≫ b = (E A).hom ≫ point A := pullback.condition
    change (inc A ≫ b) x = y
    rw [he]
    change PrimeSpectrum.comap (residue A) ((E A).hom x) = closedPoint A
    rw [Subsingleton.elim ((E A).hom x) (closedPoint (ResidueField A))]
    exact comap_closedPoint _
  choose f hf using hr
  have hi : Topology.IsInducing (j ∘ f) := by
    rw [show j ∘ f = inc A from funext hf]
    exact (inc A).isEmbedding.isInducing
  have h := j.isEmbedding.isInducing.continuous_iff.mpr hi.continuous
  exact (Topology.IsInducing.of_comp h j.continuous hi).topologicalKrullDim_le.trans
    (fiberBound A hd hs b hm)

end

/-- The pencil supplies both a nonzero section by duality and, at each
closed point, a cut supported in an affine open. -/
theorem result : Specs.GeoVolumeTwo.ExceptionalGeneration.result.{u} := by
  intro A _ _ _ _ _ hd hn hs hr
  obtain ⟨he,hl⟩ := degree A hd hn hs hr
  refine ⟨he,hl,?_⟩
  intro D hc ht
  obtain ⟨_,_,_,_,hm,sec,_,c,hg⟩ := RationalBlowup.result A hd hs hr
  have := closedFibre A
  have := SurfaceModels.noetherian (SurfaceModels.transfer _ hm.1 hs)
  have : IsLocallyNoetherian (E A).left := LocallyOfFiniteType.isLocallyNoetherian (inc A)
  have : IsProper (B A).hom := hm.1.2.2.1
  have : IsProper (E A).hom := inferInstanceAs (IsProper (pullback.snd (B A).hom (point A)))
  have : CompactSpace (E A).left := QuasiCompact.compactSpace_of_compactSpace (E A).hom
  have : IsNoetherian (E A).left := AlgebraicGeometry.IsNoetherian.mk
  obtain ⟨h₀,hL,h₁,_⟩ := dimensions A (fibreIdeal A) (residueConstants A hd hs hr) sec c hg
  have hdim := (embeddingDimension A hd hn).trans_eq hL.symm
  obtain ⟨s,t,ha,hb,hcov⟩ := pair (E A).hom (line A) (fibreSystem A) (fibreDimension A hd hs hm.1)
  have hpair := pencilOfSections s t hcov
  have := pencilEpi _ _ hpair
  obtain ⟨e⟩ := pencilKernel _ _ (line A) hpair
  exact generationByAffineCuts ht hc (line A) h₁
    (sectionOfPencil ht (line A) h₀ hdim _ e) (cutsOfPair (E A).hom (line A) s t ha hb hcov)

end GeoVolumeTwo.ExceptionalGeneration
