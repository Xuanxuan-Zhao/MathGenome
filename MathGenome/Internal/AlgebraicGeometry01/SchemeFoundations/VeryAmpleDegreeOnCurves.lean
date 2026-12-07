import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.VeryAmpleDegreeOnCurves
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CurveDivisorDegree
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SmoothEmbeddingAdjunction
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProperProjectiveSpace
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RepresentableProjectivePoints
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
import Mathlib.RingTheory.Nakayama
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CurveRiemannRoch
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite Order TopologicalSpace
open scoped AlgebraicGeometry ZeroObject

universe u

namespace SchemeFoundations.VeryAmpleDegreeOnCurves

open Specs.SchemeFoundations.VeryAmpleDegreeOnCurves
open Specs.SchemeFoundations.CurveRiemannRoch
open Specs.SchemeFoundations.TraceDualityForLineBundles (IsProjectiveOver)
open Specs.SchemeFoundations.SmoothProjectiveDuality (HSheaf)
open Specs.SchemeFoundations.SmoothEmbeddingAdjunction (projective)
open Specs.SchemeFoundations.RelativeDifferentialSheaf
open Specs.SchemeFoundations.DerivedSchemeSections (baseCohomologyValue)
open Specs.SchemeFoundations.CurveDivisorDegree (degreeValue eulerCharacteristicValue)
open SchemeFoundations.Specs.IntegralCurves (NormalProperCurve)
open SchemeFoundations.DivisorSpecs SchemeFoundations.LineBundleSpecs

noncomputable section

set_option maxHeartbeats 900000
set_option linter.style.haveILetI false

theorem canonicalDegreeAndRiemannRoch_conditional
    (rr : RiemannRochStatement.{u}) : CanonicalDegreeAndRiemannRoch.{u} := by
  intro k _ _ X _ p _ hp hd
  exact (rr k X p hp hd).2.2

open private regularStalks_of_smooth from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SmoothnessAndGeometricRegularityOverField

private def asNormalProperCurve {k : Type u} [Field k] {X : Scheme.{u}} [IsIntegral X]
    (p : X ⟶ Spec (CommRingCat.of k)) [Smooth p] [IsProper p]
    (hd : topologicalKrullDim X = 1) : NormalProperCurve k where
  scheme := X
  structureMap := p
  isCurve := ⟨inferInstance, inferInstance, inferInstance, hd⟩
  normal x := by
    letI := regularStalks_of_smooth p x
    apply AdvCommAlg.Normality.regularLocal_low_dimension_integrallyClosed
    rw [ringKrullDim_stalk_eq_coheight]
    letI : PartialOrder X := specializationOrder X
    have h := coheight_le_krullDim x
    rw [← krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α := X))] at h
    change (coheight x : WithBot ℕ∞) ≤ topologicalKrullDim X at h
    simpa only [hd] using h

open private fiberOrder fiberOrder_equation from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CartierWeilComparison
open private isWeilImage_toWeil eulerIso from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CurveDivisorDegree

private lemma cartierDegree_eq_cycleDegree {k : Type u} [Field k] (X : NormalProperCurve k)
    (D : CartierDiv X.scheme) :
    cartierDegree X.structureMap D =
      degreeValue X (CartierWeilComparison.toWeil X.scheme D) := by
  apply finsum_congr
  intro x
  congr 1
  let a := D.toMul.val ⟨x, trivial⟩
  have ha : equationClass x a.out = a := Quotient.out_eq a
  change Scheme.ord a.out.val x = (fiberOrder x a).toAdd
  rw [← fiberOrder_equation x a.out, ha]

private lemma degree_eq_cartierDegree {k : Type u} [Field k] (X : NormalProperCurve k)
    (L : LineBundle X.scheme) (D : CartierDiv X.scheme) (e : associatedModule D ≅ L.val) :
    lineBundleDegree X.structureMap L = cartierDegree X.structureMap D := by
  change CurveDivisorDegree.eulerCharacteristic X L.val -
    CurveDivisorDegree.eulerCharacteristic X (unit X.scheme) = _
  rw [← eulerIso X e, cartierDegree_eq_cycleDegree X D]
  exact ((CurveDivisorDegree.eulerFormula X).2 D _ (isWeilImage_toWeil X D)).symm

open private fractionalModel fractionalModelIso from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CartierPicard

private def globalSectionsIso {k : Type u} [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (F : X.Modules) :
    HSheaf p F 0 ≅ (DerivedSchemeSections.baseScalars p ⊤).obj
      ((DerivedSchemeSections.sections (⊤ : X.Opens)).obj F) :=
  (DerivedSchemeSections.baseScalars p ⊤).mapIso
    ((DerivedSchemeSections.sections (⊤ : X.Opens)).rightDerivedZeroIsoSelf.app F)

private lemma ord_nonneg_of_inStalk {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]
    (x : X) {f : X.functionField} (hf : f ≠ 0)
    (h : f ∈ (algebraMap (X.presheaf.stalk x) X.functionField).range) :
    0 ≤ Scheme.ord f x := by
  by_cases hx : coheight x = 1
  · rw [Scheme.le_ord_iff hx hf]
    obtain ⟨a, rfl⟩ := h
    letI := krullDimLE_of_coheight_le hx.le
    exact Ring.ordFrac_ge_one_of_ne_zero (fun ha ↦ hf (ha ▸ map_zero _))
  · rw [Scheme.ord_eq_zero_of_coheight_neq_one hx]

private lemma globalFractionalSection_nonneg_degree {k : Type u} [Field k]
    (X : NormalProperCurve k) (D : CartierDiv X.scheme)
    (s : Section (fractionalModel D) ⊤) (hs : s ≠ 0) :
    0 ≤ cartierDegree X.structureMap D := by
  let F := X.scheme.functionField
  let x₀ : (⊤ : X.scheme.Opens) := ⟨genericPoint X.scheme, trivial⟩
  let a : F := fractionalValue s x₀
  have hconst (x y : (⊤ : X.scheme.Opens)) : fractionalValue s x = fractionalValue s y := by
    have hpre : PreirreducibleSpace (⊤ : X.scheme.Opens) :=
      (⊤ : X.scheme.Opens).isOpen.isOpenEmbedding_subtypeVal.preirreducibleSpace
    have hloc : IsLocallyConstant (fun z ↦ fractionalValue s z) := s.val.property
    exact hloc.apply_eq_of_isPreconnected hpre.isPreirreducible_univ.isPreconnected
      (Set.mem_univ x) (Set.mem_univ y)
  have ha : a ≠ 0 := by
    intro h
    apply hs
    apply Subtype.ext
    apply Subtype.ext
    funext x
    exact (hconst x x₀).trans h
  let a' : Fˣ := Units.mk0 a ha
  let E := D + principalCartierHom X.scheme (Additive.ofMul a')
  have hE : cartierDegree X.structureMap E = cartierDegree X.structureMap D := by
    simp only [cartierDegree_eq_cycleDegree, E, map_add, CartierWeilComparison.toWeil_principal]
    rw [CurveDivisorDegree.principalDegreeZero X _ ⟨a', fun x ↦ CartierAndWeilDivisors.principalWeil_apply a' x⟩, add_zero]
  rw [← hE, cartierDegree_eq_cycleDegree]
  apply finsum_nonneg
  intro x
  obtain ⟨U, hx, g, hg⟩ := CartierAndWeilDivisors.exists_equation D x
  obtain ⟨r, hr⟩ := s.property (⟨x, trivial⟩ : (⊤ : X.scheme.Opens)) g (hg ⟨x, hx⟩).symm
  change fractionalValue s ⟨x, trivial⟩ = (↑g⁻¹ : F) * _ at hr
  rw [hconst ⟨x, trivial⟩ x₀] at hr
  have h : g.val * a ∈ (algebraMap (X.scheme.presheaf.stalk x) F).range := by
    refine ⟨r, ?_⟩
    change a = (↑g⁻¹ : F) * algebraMap (X.scheme.presheaf.stalk x) F r at hr
    rw [hr, ← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]
  have ho := ord_nonneg_of_inStalk x (mul_ne_zero g.ne_zero ha) h
  rw [Scheme.ord_mul g.ne_zero ha] at ho
  change 0 ≤ X.structureMap.residueDegree x •
    weilCoefficient (CartierWeilComparison.toWeil X.scheme E) x
  apply nsmul_nonneg
  rw [show E = D + principalCartierHom X.scheme (Additive.ofMul a') from rfl,
    map_add, CartierWeilComparison.toWeil_principal]
  change 0 ≤ weilCoefficient (CartierWeilComparison.toWeil X.scheme D) x +
    weilCoefficient (CartierAndWeilDivisors.principalWeil X.scheme (Additive.ofMul a')) x
  rw [CartierWeilComparison.toWeil_equation hg ⟨x, hx⟩,
    CartierAndWeilDivisors.principalWeil_apply]
  exact ho

private lemma h0_eq_zero_of_cartierDegree_neg {k : Type u} [Field k]
    (X : NormalProperCurve k) (D : CartierDiv X.scheme)
    (hD : cartierDegree X.structureMap D < 0) : h0 X.structureMap D = 0 := by
  let p := X.structureMap
  let e := ((baseCohomologyValue p ⊤ 0).mapIso (fractionalModelIso D)).symm ≪≫
    globalSectionsIso p (fractionalModel D)
  haveI : Subsingleton (Section (fractionalModel D) ⊤) := subsingleton_of_forall_eq 0
    (fun s ↦ Classical.byContradiction fun hs ↦
      (not_le_of_gt hD) (globalFractionalSection_nonneg_degree X D s hs))
  letI : Subsingleton ((DerivedSchemeSections.baseScalars p ⊤).obj
      ((DerivedSchemeSections.sections (⊤ : X.scheme.Opens)).obj (fractionalModel D))) :=
    inferInstanceAs (Subsingleton (Section (fractionalModel D) ⊤))
  haveI : Subsingleton (HSheaf p (associatedModule D) 0) :=
    e.toLinearEquiv.injective.subsingleton
  exact Module.finrank_eq_zero_of_subsingleton _ _

open private eulerOfBound coheight_eq_one_of_ne_generic closed_of_coheight_one
  coheight_genericPoint cartierWeilEquiv pointDivisor point_degree
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CurveDivisorDegree
open private coherent_isQuasicoherent from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CoherentModules

private lemma cartierDegree_sub {k : Type u} [Field k] (X : NormalProperCurve k)
    (D E : CartierDiv X.scheme) :
    cartierDegree X.structureMap (D - E) =
      cartierDegree X.structureMap D - cartierDegree X.structureMap E := by
  simp only [cartierDegree_eq_cycleDegree, map_sub]

private lemma firstCohomology_zero_of_degree_gt {k : Type u} [Field k] [IsAlgClosed k]
    (X : NormalProperCurve k) [Smooth X.structureMap] (hp : IsProjectiveOver X.structureMap)
    (rr : RiemannRochStatement.{u})
    (K : CartierDiv X.scheme) (hK : Nonempty (associatedModule K ≅
      relativeDifferentialForms X.structureMap 1)) (D : CartierDiv X.scheme)
    (hd : cartierDegree X.structureMap K < cartierDegree X.structureMap D) :
    IsZero (HSheaf X.structureMap (associatedModule D) 1) := by
  let p := X.structureMap
  obtain ⟨⟨e, _⟩, hv, hrr⟩ := rr k X.scheme p hp X.isCurve.2.2.2
  have hneg : cartierDegree p (K - D) < 0 := by
    rw [cartierDegree_sub X]
    exact sub_neg.mpr hd
  have hcD := FiniteTwistPresentations.lineBundle_coherent _
    (CartierAndWeilDivisors.associatedLine X.scheme D)
  have hcz := FiniteTwistPresentations.lineBundle_coherent _ (LineBundles.unitIsLineBundle X.scheme)
  have hh0 : Module.finrank k (HSheaf p (unit X.scheme) 0) = 1 := by
    rw [← e.finrank_eq, Module.finrank_self]
  have heuler := (CurveDivisorDegree.eulerFormula X).2 D _ (isWeilImage_toWeil X D)
  change degreeValue X (CartierWeilComparison.toWeil X.scheme D) =
    CurveDivisorDegree.eulerCharacteristic X (associatedModule D) -
      CurveDivisorDegree.eulerCharacteristic X (unit X.scheme) at heuler
  rw [← cartierDegree_eq_cycleDegree X,
    eulerOfBound X _ 2 (hv _ (coherent_isQuasicoherent hcD)),
    eulerOfBound X _ 2 (hv _ (coherent_isQuasicoherent hcz))] at heuler
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, one_mul, pow_one,
    show Module.finrank k (Specs.SchemeFoundations.CurveDivisorDegree.H X (unit X.scheme) 0) =
      1 from hh0, Nat.cast_one] at heuler
  have hrrD := (hrr K hK).2 D
  rw [h0_eq_zero_of_cartierDegree_neg X _ hneg] at hrrD
  change (h0 p D : ℤ) - (0 : ℕ) = _ at hrrD
  letI : Module.Finite k (HSheaf p (associatedModule D) 1) :=
    (CurveDivisorDegree.finiteCohomology X _ hcD).1 1
  apply ModuleCat.isZero_iff_subsingleton.mpr
  apply (Module.finrank_eq_zero_iff_of_free k (HSheaf p (associatedModule D) 1)).mp
  change cartierDegree p D =
    (h0 p D : ℤ) + (-1) * (Module.finrank k (HSheaf p (associatedModule D) 1) : ℤ) -
      (1 + (-1) * (genus p : ℤ)) at heuler
  omega

private def cartierPoint {k : Type u} [Field k] (X : NormalProperCurve k)
    (x : X.scheme) (hx : coheight x = 1) : CartierDiv X.scheme :=
  (cartierWeilEquiv X).symm (pointDivisor X.scheme x hx)

private lemma toWeil_cartierPoint {k : Type u} [Field k] (X : NormalProperCurve k)
    (x : X.scheme) (hx : coheight x = 1) :
    CartierWeilComparison.toWeil X.scheme (cartierPoint X x hx) = pointDivisor X.scheme x hx :=
  (cartierWeilEquiv X).apply_symm_apply _

private lemma cartierPoint_degree {k : Type u} [Field k] [IsAlgClosed k]
    (X : NormalProperCurve k) (x : X.scheme) (hx : coheight x = 1) :
    cartierDegree X.structureMap (cartierPoint X x hx) = 1 := by
  rw [cartierDegree_eq_cycleDegree, toWeil_cartierPoint]
  change CurveDivisorDegree.degree X (pointDivisor X.scheme x hx) = 1
  rw [point_degree]
  letI := Specs.SchemeFoundations.CurveDivisorDegree.residueAlgebra X x
  rw [X.structureMap.residueDegree_eq_finrank]
  letI := CurveDivisorDegree.residueFieldFinite X x (closed_of_coheight_one X hx)
  let e : k ≃ₐ[k] X.scheme.residueField x := AlgEquiv.ofBijective (Algebra.ofId _ _)
    IsAlgClosed.algebraMap_bijective_of_isIntegral
  rw [← e.toLinearEquiv.finrank_eq, Module.finrank_self, Nat.cast_one]

open private isIso_sectionMap_iff nonvanishing_of_frame_coefficient
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles

private lemma lineBundle_of_rank_one {X : Scheme.{u}} {M : X.Modules}
    (h : IsLocallyFreeOfRank M 1) : IsLineBundle M := by
  intro x
  obtain ⟨U, hx, ⟨b⟩⟩ := h x
  let s : Section M U := b.basis (Over.mk (𝟙 U)) 0
  have hs : IsIso (sectionMap s) := by
    refine (isIso_sectionMap_iff s).mpr fun W hWU ↦ ?_
    let i : Over.mk (homOfLE hWU) ⟶ Over.mk (𝟙 U) :=
      Over.homMk (homOfLE hWU) (Category.comp_id _)
    have he : restrictSection (homOfLE hWU) s = b.basis (Over.mk (homOfLE hWU)) 0 :=
      b.map_basis i 0
    change Function.Bijective (fun r : Γ(X, W) ↦ r • restrictSection (homOfLE hWU) s)
    rw [he]
    let B := b.basis (Over.mk (homOfLE hWU))
    let e := (Module.Basis.singleton (Fin 1) Γ(X, W)).equiv B (Equiv.refl _)
    have h1 : e 1 = B 0 := by
      simpa only [Module.Basis.singleton_apply, Equiv.refl_apply] using
        (Module.Basis.singleton (Fin 1) Γ(X, W)).equiv_apply (b' := B) 0 (Equiv.refl _)
    change Function.Bijective (fun r : Γ(X, W) ↦ r • B 0)
    suffices (fun r : Γ(X, W) ↦ r • B 0) = e by rw [this]; exact e.bijective
    funext r
    calc
      r • B 0 = r • e 1 := congrArg (r • ·) h1.symm
      _ = e (r • 1) := (e.map_smul r 1).symm
      _ = e r := by rw [smul_eq_mul, mul_one]
  exact ⟨U, hx, ⟨(asIso (sectionMap s)).symm⟩⟩

private theorem canonical_isLineBundle {k : Type u} [Field k] {X : Scheme.{u}}
    [IsIntegral X] (p : X ⟶ Spec (CommRingCat.of k)) [Smooth p]
    (hp : IsProjectiveOver p) (hd : topologicalKrullDim X = 1) :
    IsLineBundle (relativeDifferentialForms p 1) := by
  obtain ⟨n, i, hi, rfl⟩ := hp
  letI : IsClosedImmersion i := hi
  have hpure : Specs.SchemeFoundations.SmoothEmbeddingAdjunction.PureDimension X 1 := by
    intro T hT
    rw [irreducibleComponents_eq_singleton, Set.mem_singleton_iff] at hT
    subst T
    let e := Homeomorph.Set.univ X
    exact (IsHomeomorph.topologicalKrullDim_eq e e.isHomeomorph).trans hd
  obtain ⟨q⟩ := SmoothEmbeddingAdjunction.shortExactConormalSequence k n i
  let A := ShortComplex.mk q.inclusion q.projection q.zero
  have hn : 1 ≤ n := (SmoothEmbeddingAdjunction.regularEmbedding k n 1 i hpure).1
  have hB : IsLocallyFreeOfRank A.X₂ (n - 1 + 1) := by
    rw [Nat.sub_add_cancel hn]
    intro z
    obtain ⟨U, hz, ⟨b⟩⟩ := TopExteriorPullback.projectiveDifferentialsRank k n (i z)
    obtain ⟨b', _⟩ := TopExteriorPullback.pullbackLocalFrame i b
    exact ⟨i ⁻¹ᵁ U, hz, ⟨b'⟩⟩
  have hC := DeterminantExactSequence.quotientRank A q.exact (n - 1) 1
    (SmoothEmbeddingAdjunction.conormalRank k n 1 i hpure) hB
    (SmoothEmbeddingAdjunction.smooth_differentials_finite_locally_free _)
  exact lineBundle_of_rank_one (SchemeFoundations.exteriorPower_isLocallyFreeOfRank_one hC)

private theorem proper_of_projective {k : Type u} [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (hp : IsProjectiveOver p) : IsProper p := by
  obtain ⟨n, i, hi, rfl⟩ := hp
  letI := ProperProjectiveSpace.isProper (Spec (CommRingCat.of k)) n
  infer_instance

private lemma h0_formula_of_degree_gt {k : Type u} [Field k] [IsAlgClosed k]
    (X : NormalProperCurve k) [Smooth X.structureMap] (hp : IsProjectiveOver X.structureMap)
    (rr : RiemannRochStatement.{u})
    (K : CartierDiv X.scheme) (hK : Nonempty (associatedModule K ≅
      relativeDifferentialForms X.structureMap 1)) (D : CartierDiv X.scheme)
    (hd : cartierDegree X.structureMap K < cartierDegree X.structureMap D) :
    (h0 X.structureMap D : ℤ) = cartierDegree X.structureMap D + 1 - (genus X.structureMap : ℤ) := by
  have h := ((rr k X.scheme X.structureMap hp X.isCurve.2.2.2).2.2 K hK).2 D
  have hneg : cartierDegree X.structureMap (K - D) < 0 := by
    rw [cartierDegree_sub X]
    exact sub_neg.mpr hd
  rw [h0_eq_zero_of_cartierDegree_neg X _ hneg, Nat.cast_zero, sub_zero] at h
  exact h

private lemma exists_fractional_section_not_in_of_h0_lt {k : Type u} [Field k]
    (X : NormalProperCurve k) (C E : CartierDiv X.scheme)
    (h : h0 X.structureMap C < h0 X.structureMap E) :
    ∃ (s : Section (fractionalModel E) ⊤) (x : (⊤ : X.scheme.Opens)),
      ¬ InFractionalStalk C x.1 (fractionalValue s x) := by
  classical
  by_contra! hall
  let p := X.structureMap
  let G (D : CartierDiv X.scheme) := (DerivedSchemeSections.baseScalars p ⊤).obj
    ((DerivedSchemeSections.sections (⊤ : X.scheme.Opens)).obj (fractionalModel D))
  let e (D : CartierDiv X.scheme) : HSheaf p (associatedModule D) 0 ≅ G D :=
    ((baseCohomologyValue p ⊤ 0).mapIso (fractionalModelIso D)).symm ≪≫
      globalSectionsIso p (fractionalModel D)
  let i : G E →ₗ[k] G C :=
    { toFun := fun s ↦ ⟨s.val, hall s⟩
      map_add' := fun _ _ ↦ Subtype.ext rfl
      map_smul' := fun _ _ ↦ Subtype.ext rfl }
  have hi : Function.Injective i := fun a b hab ↦
    Subtype.ext (congrArg (fun s : G C ↦ s.val) hab)
  letI : Module.Finite k (HSheaf p (associatedModule C) 0) :=
    (CurveDivisorDegree.finiteCohomology X _
      (FiniteTwistPresentations.lineBundle_coherent _
        (CartierAndWeilDivisors.associatedLine X.scheme C))).1 0
  letI : Module.Finite k (G C) :=
    Module.Finite.of_surjective (e C).toLinearEquiv.toLinearMap (e C).toLinearEquiv.surjective
  exact (not_le_of_gt h) (calc
    h0 p E = Module.finrank k (G E) := (e E).toLinearEquiv.finrank_eq
    _ ≤ Module.finrank k (G C) := LinearMap.finrank_le_finrank_of_injective hi
    _ = h0 p C := (e C).toLinearEquiv.finrank_eq.symm)

open private fractional_away exists_parameter_ratio inclusion_at_point stab_at_point
  residueOfSection residueOfFraction coordinate coordinate_spec coordinate_eq
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CurveDivisorDegree

private lemma exists_section_nonzero_residue {k : Type u} [Field k]
    (X : NormalProperCurve k) {C E : CartierDiv X.scheme} (x : X.scheme) (hx : coheight x = 1)
    (hCE : CartierWeilComparison.toWeil X.scheme E =
      CartierWeilComparison.toWeil X.scheme C + pointDivisor X.scheme x hx)
    (h : h0 X.structureMap C < h0 X.structureMap E)
    {V : X.scheme.Opens} (hxV : x ∈ V) {g : X.scheme.functionFieldˣ} (hg : HasEquation E V g) :
    ∃ s : Section (fractionalModel E) ⊤,
      residueOfSection (hg ⟨x, hxV⟩).symm s (by trivial) ≠ 0 := by
  obtain ⟨s, y, hy⟩ := exists_fractional_section_not_in_of_h0_lt X C E h
  have hyx : y.1 = x := by
    by_contra hne
    exact hy ((fractional_away X hx hCE hne _).mpr (s.prop y))
  obtain ⟨U, hxU, f, hf⟩ := CartierAndWeilDivisors.exists_equation C x
  obtain ⟨t, ht, hspan⟩ := exists_parameter_ratio X hx hCE hxU hxV hf hg
  refine ⟨s, fun hz ↦ hy ?_⟩
  have hy' : y = ⟨x, trivial⟩ := Subtype.ext hyx
  rw [hy']
  exact (stab_at_point (hf ⟨x, hxU⟩).symm (hg ⟨x, hxV⟩).symm t ht hspan
    _ (s.prop ⟨x, trivial⟩)).mpr hz

open private fractionalFrameSection fieldValue_res from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CartierAndWeilDivisors
open private fractionalValue_smul fractionalValue_res from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CartierPicard

private lemma isIso_sectionMap_of_iso {X : Scheme.{u}} {M N : X.Modules}
    (e : M ≅ N) {V : X.Opens} (t : Section M V) (h : IsIso (sectionMap t)) :
    IsIso (sectionMap (e.hom.app V t)) := by
  refine (isIso_sectionMap_iff _).mpr fun B hB ↦ ?_
  have hb := (isIso_sectionMap_iff t).mp h B hB
  let i : B ⟶ V := homOfLE hB
  change Function.Bijective (fun a : Γ(X, B) ↦ a • restrictSection i (e.hom.app V t))
  have hcomp : (fun a : Γ(X, B) ↦ a • restrictSection i (e.hom.app V t)) =
      e.hom.app B ∘ (fun a : Γ(X, B) ↦ a • restrictSection i t) := by
    funext a
    exact ((e.hom.app_smul a (restrictSection i t)).trans
      (congrArg (fun b ↦ a • b) (PresheafOfModules.naturality_apply e.hom.val i.op t))).symm
  rw [hcomp]
  exact (ConcreteCategory.bijective_of_isIso (e.hom.app B)).comp hb

private lemma nonvanishing_of_unit_coordinate {X : Scheme.{u}} [IsIntegral X]
    {E : CartierDiv X} (L : LineBundle X) (e : fractionalModel E ≅ L.val)
    {x : X} {V : X.Opens} (hxV : x ∈ V) {g : X.functionFieldˣ} (hg : HasEquation E V g)
    (s : Section (fractionalModel E) ⊤) (c : X.presheaf.stalk x)
    (hc : IsUnit c)
    (hs : fractionalValue s ⟨x, trivial⟩ =
      (↑g⁻¹ : X.functionField) * algebraMap (X.presheaf.stalk x) X.functionField c) :
    x ∈ nonvanishing (e.hom.app ⊤ s) := by
  obtain ⟨W₀, hx₀, r₀, hr₀⟩ := X.presheaf.exists_germ_eq c
  let W := W₀ ⊓ V
  have hxW : x ∈ W := ⟨hx₀, hxV⟩
  let r : Γ(X, W) := X.presheaf.map (homOfLE inf_le_left : W ⟶ W₀).op r₀
  have hr : X.presheaf.germ W x hxW r = c := by
    rw [X.presheaf.germ_res_apply]
    exact hr₀
  let t : Section (fractionalModel E) V := fractionalFrameSection E V g hg
  obtain ⟨t', ht', hframe⟩ := CartierAndWeilDivisors.fractionalFrame X E V g hg
  have ht : t' = t := Subtype.ext (Subtype.ext (funext ht'))
  subst t'
  have hframe₀ : IsIso (sectionMap ((fractionalModelIso E).hom.app V t)) := hframe
  have hframe₁ := isIso_sectionMap_of_iso (fractionalModelIso E).symm
    ((fractionalModelIso E).hom.app V t) hframe₀
  have ht₀ : (fractionalModelIso E).inv.app V ((fractionalModelIso E).hom.app V t) = t :=
    congrArg (fun f : fractionalModel E ⟶ fractionalModel E ↦ f.app V t)
      (fractionalModelIso E).hom_inv_id
  change IsIso (sectionMap ((fractionalModelIso E).inv.app V ((fractionalModelIso E).hom.app V t)))
    at hframe₁
  rw [ht₀] at hframe₁
  have hframe' := isIso_sectionMap_of_iso e t hframe₁
  have heq : restrictSection (M := fractionalModel E) (homOfLE (show W ≤ ⊤ from le_top)) s =
      r • restrictSection (M := fractionalModel E) (homOfLE (show W ≤ V from inf_le_right)) t := by
    apply Subtype.ext
    apply Subtype.ext
    funext y
    have hpre : PreirreducibleSpace (⊤ : X.Opens) :=
      (⊤ : X.Opens).isOpen.isOpenEmbedding_subtypeVal.preirreducibleSpace
    change fractionalValue s ⟨y.1, trivial⟩ =
      sectionInField y r * (↑g⁻¹ : X.functionField)
    have hloc : IsLocallyConstant (fun z ↦ fractionalValue s z) := s.val.property
    have hconst : fractionalValue s ⟨y.1, trivial⟩ = fractionalValue s ⟨x, trivial⟩ :=
      hloc.apply_eq_of_isPreconnected hpre.isPreirreducible_univ.isPreconnected
        (Set.mem_univ _) (Set.mem_univ _)
    rw [hconst, sectionInField_eq y ⟨x, hxW⟩]
    simpa only [sectionInField, RingHom.comp_apply, hr, mul_comm] using hs
  let i : W ⟶ ⊤ := homOfLE le_top
  let j : W ⟶ V := homOfLE inf_le_right
  have heq' : restrictSection (M := L.val) i (e.hom.app ⊤ s) =
      r • restrictSection (M := L.val) j (e.hom.app V t) := calc
    restrictSection i (e.hom.app ⊤ s) = e.hom.app W (restrictSection i s) :=
      (PresheafOfModules.naturality_apply e.hom.val i.op s).symm
    _ = e.hom.app W (r • restrictSection j t) := congrArg (e.hom.app W) heq
    _ = r • e.hom.app W (restrictSection j t) := e.hom.app_smul _ _
    _ = r • restrictSection j (e.hom.app V t) :=
      congrArg (fun b : Section L.val W ↦ r • b)
        (PresheafOfModules.naturality_apply e.hom.val j.op t)
  apply nonvanishing_of_frame_coefficient (e.hom.app ⊤ s) (e.hom.app V t) hframe'
    le_top inf_le_right r heq'
  exact (X.mem_basicOpen' (f := r) ⟨x, hxW⟩).mpr (hr.symm ▸ hc)

private lemma coheight_of_closedPoint {k : Type u} [Field k] (X : NormalProperCurve k)
    {x : X.scheme} (hx : IsClosed ({x} : Set X.scheme)) : coheight x = 1 := by
  apply coheight_eq_one_of_ne_generic X
  intro he
  subst x
  have huniv : ({genericPoint X.scheme} : Set X.scheme) = Set.univ :=
    hx.closure_eq.symm.trans (genericPoint_spec X.scheme).def
  letI : Subsingleton X.scheme := ⟨fun a b ↦
    (show a = genericPoint X.scheme from Set.mem_singleton_iff.mp (huniv.symm ▸ Set.mem_univ a)).trans
      (show b = genericPoint X.scheme from Set.mem_singleton_iff.mp (huniv.symm ▸ Set.mem_univ b)).symm⟩
  have hh := topologicalKrullDim_zero_of_discreteTopology X.scheme
  rw [X.isCurve.2.2.2] at hh
  norm_num at hh

private lemma h0_sub_point_lt {k : Type u} [Field k] [IsAlgClosed k]
    (X : NormalProperCurve k) [Smooth X.structureMap] (hp : IsProjectiveOver X.structureMap)
    (rr : RiemannRochStatement.{u})
    (K : CartierDiv X.scheme) (hK : Nonempty (associatedModule K ≅
      relativeDifferentialForms X.structureMap 1)) (D : CartierDiv X.scheme)
    (hD : 2 * (genus X.structureMap : ℤ) ≤ cartierDegree X.structureMap D)
    (x : X.scheme) (hx : coheight x = 1) :
    h0 X.structureMap (D - cartierPoint X x hx) < h0 X.structureMap D := by
  have hcan := ((rr k X.scheme X.structureMap hp X.isCurve.2.2.2).2.2 K hK).1
  have hdeg : cartierDegree X.structureMap (D - cartierPoint X x hx) =
      cartierDegree X.structureMap D - 1 := by
    rw [cartierDegree_sub X, cartierPoint_degree]
  have h₁ := h0_formula_of_degree_gt X hp rr K hK D (by omega)
  have h₂ := h0_formula_of_degree_gt X hp rr K hK (D - cartierPoint X x hx) (by omega)
  omega

private lemma section_nonvanishing_at_closedPoint {k : Type u} [Field k] [IsAlgClosed k]
    (X : NormalProperCurve k) [Smooth X.structureMap] (hp : IsProjectiveOver X.structureMap)
    (rr : RiemannRochStatement.{u})
    (K : CartierDiv X.scheme) (hK : Nonempty (associatedModule K ≅
      relativeDifferentialForms X.structureMap 1))
    (L : LineBundle X.scheme) (D : CartierDiv X.scheme) (e : associatedModule D ≅ L.val)
    (hD : 2 * (genus X.structureMap : ℤ) ≤ cartierDegree X.structureMap D)
    (x : X.scheme) (hx : IsClosed ({x} : Set X.scheme)) :
    ∃ s : Section L.val ⊤, x ∈ nonvanishing s := by
  have hc := coheight_of_closedPoint X hx
  let P := cartierPoint X x hc
  have hCE : CartierWeilComparison.toWeil X.scheme D =
      CartierWeilComparison.toWeil X.scheme (D - P) + pointDivisor X.scheme x hc := by
    rw [← toWeil_cartierPoint, ← map_add, sub_add_cancel]
  obtain ⟨V, hxV, g, hg⟩ := CartierAndWeilDivisors.exists_equation D x
  obtain ⟨s, hs⟩ := exists_section_nonzero_residue X x hc hCE
    (h0_sub_point_lt X hp rr K hK D hD x hc) hxV hg
  let e' := fractionalModelIso D ≪≫ e
  let a := fractionalValue s ⟨x, trivial⟩
  let c := coordinate (hg ⟨x, hxV⟩).symm a (s.prop ⟨x, trivial⟩)
  have hu := (IsLocalRing.residue_ne_zero_iff_isUnit c).mp hs
  exact ⟨e'.hom.app ⊤ s, nonvanishing_of_unit_coordinate L e' hxV hg s c hu
    (coordinate_spec (hg ⟨x, hxV⟩).symm a (s.prop ⟨x, trivial⟩))⟩

private theorem generates_of_closedPoints {X : Scheme.{u}} [JacobsonSpace X]
    (L : LineBundle X) {ι : Type u} (s : ι → Section L.val ⊤)
    (hs : ∀ x ∈ closedPoints X, ∃ i, x ∈ nonvanishing (s i)) :
    Generates L.val s := by
  rw [LineBundles.generationCover]
  let W : X.Opens := ⨆ i, nonvanishing (s i)
  change W = ⊤
  by_contra hW
  have hne : ((W : Set X)ᶜ).Nonempty := by
    by_contra! hn
    apply hW
    apply Opens.coe_eq_univ.mp
    apply Set.eq_univ_of_forall
    intro x
    by_contra hx
    have hmem : x ∈ (W : Set X)ᶜ := hx
    rw [hn] at hmem
    exact hmem
  obtain ⟨x, hxW, hx⟩ := nonempty_inter_closedPoints hne W.isOpen.isClosed_compl.isLocallyClosed
  obtain ⟨i, hi⟩ := hs x hx
  exact hxW (Opens.mem_iSup.mpr ⟨i, hi⟩)

theorem globallyGenerated_of_degree_ge_conditional
    (rr : RiemannRochStatement.{u}) : GlobalGenerationDegree.{u} := by
  intro k _ _ Y _ p _ hp hd L hL
  letI := proper_of_projective p hp
  let X := asNormalProperCurve p hd
  letI : Smooth X.structureMap := inferInstanceAs (Smooth p)
  obtain ⟨K, hK⟩ := CartierPicard.representsLineBundles X.scheme
    ⟨relativeDifferentialForms p 1, canonical_isLineBundle p hp hd⟩
  obtain ⟨D, ⟨e⟩⟩ := CartierPicard.representsLineBundles X.scheme L
  have hD : 2 * (genus X.structureMap : ℤ) ≤ cartierDegree X.structureMap D :=
    (degree_eq_cartierDegree X L D e) ▸ hL
  letI : JacobsonSpace Y := LocallyOfFiniteType.jacobsonSpace p
  exact generates_of_closedPoints L (fun s ↦ s)
    (section_nonvanishing_at_closedPoint X hp rr K hK L D e hD)

private lemma toWeil_sub_point {k : Type u} [Field k] (X : NormalProperCurve k)
    (D : CartierDiv X.scheme) (x : X.scheme) (hx : coheight x = 1) :
    CartierWeilComparison.toWeil X.scheme D =
      CartierWeilComparison.toWeil X.scheme (D - cartierPoint X x hx) + pointDivisor X.scheme x hx := by
  rw [← toWeil_cartierPoint, ← map_add, sub_add_cancel]

private def liftPointSection {k : Type u} [Field k] (X : NormalProperCurve k)
    {C E : CartierDiv X.scheme} (x : X.scheme) (hx : coheight x = 1)
    (hCE : CartierWeilComparison.toWeil X.scheme E =
      CartierWeilComparison.toWeil X.scheme C + pointDivisor X.scheme x hx)
    (s : Section (fractionalModel C) ⊤) : Section (fractionalModel E) ⊤ := by
  refine ⟨s.val, ?_⟩
  intro y
  change InFractionalStalk E y.1 (fractionalValue s y)
  by_cases hy : y.1 = x
  · obtain ⟨U, hxU, f, hf⟩ := CartierAndWeilDivisors.exists_equation C x
    obtain ⟨V, hxV, g, hg⟩ := CartierAndWeilDivisors.exists_equation E x
    obtain ⟨t, ht, _⟩ := exists_parameter_ratio X hx hCE hxU hxV hf hg
    have hy' : y = ⟨x, trivial⟩ := Subtype.ext hy
    rw [hy']
    let a := fractionalValue s (⟨x, trivial⟩ : (⊤ : X.scheme.Opens))
    have ha : InFractionalStalk C x a := s.prop ⟨x, trivial⟩
    exact inclusion_at_point (C := C) (E := E)
      (hf ⟨x, hxU⟩).symm (hg ⟨x, hxV⟩).symm t ht a ha
  · exact (fractional_away X hx hCE hy (fractionalValue s y)).mp (s.prop y)

private lemma exists_section_generating_maximalIdeal {k : Type u} [Field k] [IsAlgClosed k]
    (X : NormalProperCurve k) [Smooth X.structureMap] (hp : IsProjectiveOver X.structureMap)
    (rr : RiemannRochStatement.{u})
    (K : CartierDiv X.scheme) (hK : Nonempty (associatedModule K ≅
      relativeDifferentialForms X.structureMap 1)) (D : CartierDiv X.scheme)
    (hD : 2 * (genus X.structureMap : ℤ) + 1 ≤ cartierDegree X.structureMap D)
    (x : X.scheme) (hx : coheight x = 1) {V : X.scheme.Opens} (hxV : x ∈ V)
    {g : X.scheme.functionFieldˣ} (hg : HasEquation D V g) :
    ∃ s : Section (fractionalModel D) ⊤,
      Ideal.span (Set.singleton (coordinate (hg ⟨x, hxV⟩).symm
        (fractionalValue s ⟨x, trivial⟩) (s.prop ⟨x, trivial⟩))) =
      IsLocalRing.maximalIdeal (X.scheme.presheaf.stalk x) := by
  let E := D - cartierPoint X x hx
  have hE : 2 * (genus X.structureMap : ℤ) ≤ cartierDegree X.structureMap E := by
    dsimp [E]
    rw [cartierDegree_sub X, cartierPoint_degree]
    omega
  obtain ⟨U, hxU, f, hf⟩ := CartierAndWeilDivisors.exists_equation E x
  obtain ⟨r, hr⟩ := exists_section_nonzero_residue X x hx (toWeil_sub_point X E x hx)
    (h0_sub_point_lt X hp rr K hK E hE x hx) hxU hf
  let s := liftPointSection X (C := E) (E := D) x hx (toWeil_sub_point X D x hx) r
  refine ⟨s, ?_⟩
  obtain ⟨t, ht, hspan⟩ := exists_parameter_ratio X hx (toWeil_sub_point X D x hx) hxU hxV hf hg
  let b : X.scheme.presheaf.stalk x := coordinate (hf ⟨x, hxU⟩).symm (fractionalValue r ⟨x, trivial⟩)
    (r.prop ⟨x, trivial⟩)
  have hb : IsUnit b := (IsLocalRing.residue_ne_zero_iff_isUnit b).mp hr
  have heq : coordinate (hg ⟨x, hxV⟩).symm (fractionalValue s ⟨x, trivial⟩)
      (s.prop ⟨x, trivial⟩) = t * b := by
    apply coordinate_eq
    change fractionalValue r ⟨x, trivial⟩ = _
    rw [map_mul, ht, ← mul_assoc, ← Units.val_mul, div_eq_mul_inv, ← mul_assoc,
      inv_mul_cancel, one_mul]
    exact coordinate_spec (hf ⟨x, hxU⟩).symm _ _
  rw [heq]
  exact (Ideal.span_singleton_mul_right_unit hb t).trans hspan.symm

private lemma residue_eq_zero_iff_sub_point {k : Type u} [Field k]
    (X : NormalProperCurve k) (D : CartierDiv X.scheme) (x : X.scheme) (hx : coheight x = 1)
    {V : X.scheme.Opens} (hxV : x ∈ V) {g : X.scheme.functionFieldˣ} (hg : HasEquation D V g)
    (s : Section (fractionalModel D) ⊤) :
    residueOfSection (hg ⟨x, hxV⟩).symm s (by trivial) = 0 ↔
      InFractionalStalk (D - cartierPoint X x hx) x (fractionalValue s ⟨x, trivial⟩) := by
  obtain ⟨U, hxU, f, hf⟩ := CartierAndWeilDivisors.exists_equation (D - cartierPoint X x hx) x
  obtain ⟨t, ht, hspan⟩ := exists_parameter_ratio X hx (toWeil_sub_point X D x hx) hxU hxV hf hg
  exact (stab_at_point (hf ⟨x, hxU⟩).symm (hg ⟨x, hxV⟩).symm t ht hspan
    _ (s.prop ⟨x, trivial⟩)).symm

set_option maxHeartbeats 2500000 in
set_option backward.isDefEq.respectTransparency false in
private lemma exists_section_separating_closedPoints {k : Type u} [Field k] [IsAlgClosed k]
    (X : NormalProperCurve k) [Smooth X.structureMap] (hp : IsProjectiveOver X.structureMap)
    (rr : RiemannRochStatement.{u})
    (K : CartierDiv X.scheme) (hK : Nonempty (associatedModule K ≅
      relativeDifferentialForms X.structureMap 1)) (D : CartierDiv X.scheme)
    (hD : 2 * (genus X.structureMap : ℤ) + 1 ≤ cartierDegree X.structureMap D)
    (x y : X.scheme) (hx : coheight x = 1) (hy : coheight y = 1) (hxy : x ≠ y)
    {U V : X.scheme.Opens} (hxU : x ∈ U) (hyV : y ∈ V)
    {f g : X.scheme.functionFieldˣ} (hf : HasEquation D U f) (hg : HasEquation D V g) :
    ∃ s : Section (fractionalModel D) ⊤,
      residueOfSection (hf ⟨x, hxU⟩).symm s (by trivial) = 0 ∧
      residueOfSection (hg ⟨y, hyV⟩).symm s (by trivial) ≠ 0 := by
  let E := D - cartierPoint X x hx
  have hE : 2 * (genus X.structureMap : ℤ) ≤ cartierDegree X.structureMap E := by
    dsimp [E]
    rw [cartierDegree_sub X, cartierPoint_degree]
    omega
  obtain ⟨W, hyW, b, hb⟩ := CartierAndWeilDivisors.exists_equation E y
  obtain ⟨r, hr⟩ := exists_section_nonzero_residue X y hy (toWeil_sub_point X E y hy)
    (h0_sub_point_lt X hp rr K hK E hE y hy) hyW hb
  let s := liftPointSection X (C := E) (E := D) x hx (toWeil_sub_point X D x hx) r
  refine ⟨s, ?_, ?_⟩
  · apply (residue_eq_zero_iff_sub_point X D x hx hxU hf s).mpr
    change InFractionalStalk E x (fractionalValue r (⟨x, trivial⟩ : (⊤ : X.scheme.Opens)))
    exact r.prop ⟨x, trivial⟩
  · intro hs
    have hm := (residue_eq_zero_iff_sub_point X D y hy hyV hg s).mp hs
    let a := fractionalValue r (⟨y, trivial⟩ : (⊤ : X.scheme.Opens))
    change InFractionalStalk (D - cartierPoint X y hy) y a at hm
    have he : D - cartierPoint X y hy - cartierPoint X x hx = E - cartierPoint X y hy :=
      sub_right_comm D (cartierPoint X y hy) (cartierPoint X x hx)
    have hw : CartierWeilComparison.toWeil X.scheme (D - cartierPoint X y hy) =
        CartierWeilComparison.toWeil X.scheme (E - cartierPoint X y hy) +
          pointDivisor X.scheme x hx := by
      rw [← he]
      exact toWeil_sub_point X (D - cartierPoint X y hy) x hx
    have ha : InFractionalStalk (E - cartierPoint X y hy) y a :=
      (fractional_away X hx hw hxy.symm a).mpr hm
    exact hr ((residue_eq_zero_iff_sub_point X E y hy hyW hb r).mpr ha)

private lemma finiteStalk {X Y : Scheme.{u}} (f : X ⟶ Y) [IsFinite f]
    (hf : Topology.IsInducing f) (x : X) : (f.stalkMap x).hom.Finite := by
  classical
  let R := Y.presheaf.stalk (f x)
  let S := X.presheaf.stalk x
  letI : Algebra R S := (f.stalkMap x).hom.toAlgebra
  change (algebraMap R S).Finite
  rw [RingHom.finite_algebraMap]
  obtain ⟨U, hU, hxU, -⟩ := exists_isAffineOpen_mem_and_subset (U := ⊤)
    (x := f x) (by trivial)
  let V := f ⁻¹ᵁ U
  let A := Γ(Y, U)
  let B := Γ(X, V)
  letI : Algebra A B := (f.app U).hom.toAlgebra
  have hfin : Module.Finite A B := RingHom.finite_algebraMap.mp (f.finite_app U hU)
  obtain ⟨t, ht⟩ := hfin.fg_top
  let γ : B →+* S := (X.presheaf.germ V x hxU).hom
  let δ : A →+* R := (Y.presheaf.germ U (f x) hxU).hom
  have hγ (a : A) : γ (algebraMap A B a) = algebraMap R S (δ a) :=
    (f.germ_stalkMap_apply U x hxU a).symm
  let P : Submodule R S := Submodule.span R ↑(t.image γ)
  have hP (b : B) : γ b ∈ P := by
    have hb : b ∈ Submodule.span A (↑t : Set B) := ht.symm ▸ Submodule.mem_top
    induction hb using Submodule.span_induction with
    | mem a ha => exact Submodule.subset_span (Finset.mem_image.mpr ⟨a, ha, rfl⟩)
    | zero => rw [map_zero]; exact P.zero_mem
    | add a b _ _ ha hb => rw [map_add]; exact P.add_mem ha hb
    | smul a b _ hb =>
      rw [Algebra.smul_def, map_mul, hγ, ← Algebra.smul_def]
      exact P.smul_mem _ hb
  refine ⟨⟨t.image γ, eq_top_iff.mpr (fun z _ ↦ ?_)⟩⟩
  obtain ⟨W, hxW, w, hw⟩ := X.presheaf.exists_germ_eq z
  obtain ⟨T, hT, hTW⟩ := hf.isOpen_iff.mp W.isOpen
  let T' : Y.Opens := ⟨T, hT⟩
  have hpre : f ⁻¹ᵁ T' = W := Opens.ext hTW
  have hxT : f x ∈ T' := by
    change x ∈ f ⁻¹ᵁ T'
    rwa [hpre]
  obtain ⟨r, hr, hxr⟩ := hU.exists_basicOpen_le ⟨f x, hxT⟩ hxU
  let Z := X.basicOpen (f.app U r)
  have hZ : Z = f ⁻¹ᵁ Y.basicOpen r := (f.preimage_basicOpen r).symm
  have hxZ : x ∈ Z := hZ ▸ hxr
  have hZW : Z ≤ W := hZ ▸ hpre ▸ f.preimage_mono hr
  let w' : Γ(X, Z) := X.presheaf.map (homOfLE hZW).op w
  have hw' : X.presheaf.germ Z x hxZ w' = z := by
    rw [X.presheaf.germ_res_apply]
    exact hw
  letI : IsLocalization.Away (f.app U r) Γ(X, Z) :=
    (hU.preimage f).isLocalization_basicOpen _
  obtain ⟨n, b, hb⟩ := IsLocalization.Away.surj (f.app U r) w'
  have hprod := congrArg (X.presheaf.germ Z x hxZ).hom hb
  simp only [map_mul, map_pow] at hprod
  change X.presheaf.germ Z x hxZ w' *
      (X.presheaf.germ Z x hxZ (X.presheaf.map (homOfLE (X.basicOpen_le _)).op (f.app U r))) ^ n =
    X.presheaf.germ Z x hxZ (X.presheaf.map (homOfLE (X.basicOpen_le _)).op b) at hprod
  rw [hw', X.presheaf.germ_res_apply, X.presheaf.germ_res_apply] at hprod
  change z * (γ (algebraMap A B r)) ^ n = γ b at hprod
  rw [hγ, ← map_pow, mul_comm, ← Algebra.smul_def] at hprod
  have hu : IsUnit (δ r) := (Y.mem_basicOpen _ _ hxU).mp hxr
  exact (P.smul_mem_iff_of_isUnit (hu.pow n)).mp (hprod ▸ hP b)

private lemma stalkSurjective_of_residue_surjective
    {X Y : Scheme.{u}} (f : X ⟶ Y) (x : X)
    (hfin : (f.stalkMap x).hom.Finite)
    (hres : Function.Surjective (f.residueFieldMap x))
    (hmax : (IsLocalRing.maximalIdeal (Y.presheaf.stalk (f x))).map (f.stalkMap x).hom =
      IsLocalRing.maximalIdeal (X.presheaf.stalk x)) :
    Function.Surjective (f.stalkMap x) := by
  let R := Y.presheaf.stalk (f x)
  let S := X.presheaf.stalk x
  letI : Algebra R S := (f.stalkMap x).hom.toAlgebra
  letI : Module.Finite R S := RingHom.finite_algebraMap.mp hfin
  change Function.Surjective (Algebra.linearMap R S)
  let m := IsLocalRing.maximalIdeal R
  let P := m • (⊤ : Submodule R S)
  apply LinearMap.surjective_of_surjective_comp_mkQ _ m (IsLocalRing.maximalIdeal_le_jacobson ⊥)
  intro z
  obtain ⟨b, rfl⟩ := P.mkQ_surjective z
  obtain ⟨r, hr⟩ := hres (X.residue x b)
  obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective r
  refine ⟨a, ?_⟩
  change P.mkQ (f.stalkMap x a) = P.mkQ b
  apply (Submodule.Quotient.eq P).mpr
  change f.stalkMap x a - b ∈ P
  have hp : P = (IsLocalRing.maximalIdeal S).restrictScalars R := by
    rw [show P = m • (⊤ : Submodule R S) from rfl, Ideal.smul_top_eq_map]
    exact congrArg (Submodule.restrictScalars R)
      (show m.map (algebraMap R S) = IsLocalRing.maximalIdeal S from hmax)
  rw [hp]
  change f.stalkMap x a - b ∈ IsLocalRing.maximalIdeal S
  apply (IsLocalRing.residue_eq_zero_iff _).mp
  change X.residue x (f.stalkMap x a - b) = 0
  rw [map_sub, ← ConcreteCategory.comp_apply, ← Scheme.residue_residueFieldMap f]
  exact sub_eq_zero.mpr hr

private lemma stalkSurjective_generic_of_stalkSurjective {X Y : Scheme.{u}} [IsIntegral X]
    (f : X ⟶ Y) (x : X) (hx : Function.Surjective (f.stalkMap x)) :
    Function.Surjective (f.stalkMap (genericPoint X)) := by
  intro z
  obtain ⟨a, b, hb, hab⟩ := IsFractionRing.div_surjective (X.presheaf.stalk x) z
  obtain ⟨a', rfl⟩ := hx a
  obtain ⟨b', rfl⟩ := hx b
  let h : genericPoint X ⤳ x := genericPoint_specializes x
  let j := Y.presheaf.stalkSpecializes (f.base.hom.map_specializes h)
  let ψ := f.stalkMap (genericPoint X)
  have he (t : Y.presheaf.stalk (f x)) :
      ψ (j t) = algebraMap (X.presheaf.stalk x) X.functionField (f.stalkMap x t) :=
    f.stalkSpecializes_stalkMap_apply _ _ h t
  rw [← he, ← he] at hab
  have hb' : ψ (j b') ≠ 0 := by
    rw [he]
    exact IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb
  have hu : IsUnit (j b') := isUnit_of_map_unit ψ.hom _ (isUnit_iff_ne_zero.mpr hb')
  let u := hu.unit
  have heu : (u : Y.presheaf.stalk (f (genericPoint X))) = j b' := hu.unit_spec
  refine ⟨j a' * (↑u⁻¹), ?_⟩
  change ψ (j a' * (↑u⁻¹)) = z
  rw [← hab, map_mul, div_eq_mul_inv]
  congr 1
  symm
  apply inv_eq_of_mul_eq_one_right
  rw [← heu, ← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]
private lemma injective_of_injective_on_closedPoints {X Y : Scheme.{u}} [IsIntegral X]
    [JacobsonSpace X] (hd : topologicalKrullDim X = 1) (f : X ⟶ Y) [IsProper f]
    (hf : Set.InjOn f (closedPoints X)) : Function.Injective f := by
  have hn : ¬ Subsingleton X := by
    intro h
    have hd' := topologicalKrullDim_zero_of_discreteTopology X
    rw [hd] at hd'
    norm_num at hd'
  have hnonconstant : ¬ ∀ x : X, f x = f (genericPoint X) := by
    intro hconst
    have hsub : (closedPoints X).Subsingleton := fun x hx y hy ↦ hf hx hy
      ((hconst x).trans (hconst y).symm)
    obtain ⟨x, hx⟩ := nonempty_inter_closedPoints (Set.univ_nonempty (α := X))
      isClosed_univ.isLocallyClosed
    have hsingle : closedPoints X = {x} :=
      hsub.eq_singleton_of_mem hx.2
    have hwhole := closure_closedPoints (X := X)
    rw [hsingle, hx.2.closure_eq] at hwhole
    exact hn ⟨fun a b ↦ Set.subsingleton_singleton
      (hwhole.symm ▸ Set.mem_univ a) (hwhole.symm ▸ Set.mem_univ b)⟩
  have hbad (z : X) (hz : z ≠ genericPoint X)
      (h : f z = f (genericPoint X)) : False := by
    have hclosed := f.isClosedMap {z} (IntegralCurves.isClosed_singleton_of_ne_genericPoint hd hz)
    have hclosed' : IsClosed ({f (genericPoint X)} : Set Y) := by simpa [h] using hclosed
    have hfull : closure ({genericPoint X} : Set X) ⊆
        (f : X → Y) ⁻¹' {f (genericPoint X)} :=
      (hclosed'.preimage f.continuous).closure_subset_iff.mpr (by simp)
    rw [(genericPoint_spec X).def] at hfull
    exact hnonconstant (fun x ↦ hfull (Set.mem_univ x))
  intro x y h
  by_cases hx : x = genericPoint X
  · subst x
    exact (not_not.mp (fun hy ↦ hbad y (Ne.symm hy) h.symm))
  · by_cases hy : y = genericPoint X
    · subst y
      exact (hbad x hx h).elim
    · exact hf (IntegralCurves.isClosed_singleton_of_ne_genericPoint hd hx)
        (IntegralCurves.isClosed_singleton_of_ne_genericPoint hd hy) h

theorem finite_of_injective_on_closedPoints {X Y : Scheme.{u}} [IsIntegral X]
    [JacobsonSpace X] (hd : topologicalKrullDim X = 1) (f : X ⟶ Y) [IsProper f]
    (hf : Set.InjOn f (closedPoints X)) : IsFinite f := by
  letI := LocallyQuasiFinite.of_injective (injective_of_injective_on_closedPoints hd f hf)
  exact IsFinite.of_isProper_of_locallyQuasiFinite f

theorem closedImmersion_of_closedPointConditions {X Y : Scheme.{u}} [IsIntegral X]
    [JacobsonSpace X] (hd : topologicalKrullDim X = 1) (f : X ⟶ Y) [IsProper f]
    (hf : Set.InjOn f (closedPoints X))
    (hr : ∀ x ∈ closedPoints X, Function.Surjective (f.residueFieldMap x))
    (hm : ∀ x ∈ closedPoints X,
      (IsLocalRing.maximalIdeal (Y.presheaf.stalk (f x))).map (f.stalkMap x).hom =
        IsLocalRing.maximalIdeal (X.presheaf.stalk x)) :
    IsClosedImmersion f := by
  have hfi := injective_of_injective_on_closedPoints hd f hf
  letI := finite_of_injective_on_closedPoints hd f hf
  have hce := Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap
    f.continuous hfi f.isClosedMap
  have hs (x : X) (hx : x ∈ closedPoints X) : Function.Surjective (f.stalkMap x) :=
    stalkSurjective_of_residue_surjective f x (finiteStalk f hce.isInducing x) (hr x hx) (hm x hx)
  have hall (x : X) : Function.Surjective (f.stalkMap x) := by
    by_cases hx : x = genericPoint X
    · subst x
      obtain ⟨x, hx⟩ := nonempty_inter_closedPoints (Set.univ_nonempty (α := X))
        isClosed_univ.isLocallyClosed
      exact stalkSurjective_generic_of_stalkSurjective f x (hs x hx.2)
    · exact hs x (SchemeFoundations.IntegralCurves.isClosed_singleton_of_ne_genericPoint hd hx)
  letI : SurjectiveOnStalks f := ⟨hall⟩
  exact ⟨hce⟩

section ProjectiveCoordinates

set_option backward.isDefEq.respectTransparency false

open SchemeFoundations.DerivedSchemeSections (baseScalars sections)
open Specs.SchemeFoundations.RepresentableProjectivePoints
  (Tuple RepresentabilityStatement PullbackStatement IsUniversal HasChartCoordinates)
open Specs.SchemeFoundations.RelativeProjectiveSpace (StandardCharts projectiveSpace)

/-- A separating section gives a ratio that is a unit at just one of the
two images in the common projective chart. -/
private lemma closedPoints_injective_of_ratios {X Y : Scheme.{u}} (f : X ⟶ Y)
    {n : ℕ} (V : Fin (n + 1) → Y.Opens) {A : Type u}
    (c : (x : X) → A → X.presheaf.stalk x) (b : Fin (n + 1) → A)
    (hchart : ∀ x ∈ closedPoints X, ∃ i, f x ∈ V i ∧ IsUnit (c x (b i)))
    (hsep : ∀ x ∈ closedPoints X, ∀ y ∈ closedPoints X, x ≠ y →
      ∃ s, ¬ IsUnit (c x s) ∧ IsUnit (c y s))
    (hratio : ∀ i s, ∃ r : Γ(Y, V i), ∀ x (hx : f x ∈ V i),
        c x s = f.stalkMap x (Y.presheaf.germ (V i) (f x) hx r) * c x (b i)) :
    Set.InjOn f (closedPoints X) := by
  intro x hx y hy hxy
  by_contra hne
  obtain ⟨i, hxV, hxu⟩ := hchart x hx
  obtain ⟨s, hsx, hsy⟩ := hsep x hx y hy hne
  obtain ⟨r, hr⟩ := hratio i s
  have hyV : f y ∈ V i := hxy ▸ hxV
  have he := hr y hyV
  have hyu : IsUnit (Y.presheaf.germ (V i) (f y) hyV r) := by
    apply isUnit_of_map_unit (f.stalkMap y).hom
    exact (IsUnit.mul_iff.mp (he ▸ hsy)).1
  have hybasic := (Y.mem_basicOpen r (f y) hyV).mpr hyu
  rw [← hxy] at hybasic
  have hxu' := (Y.mem_basicOpen r (f x) hxV).mp hybasic
  exact hsx ((hr x hxV).symm ▸ (hxu'.map (f.stalkMap x).hom).mul hxu)

private lemma map_maximalIdeal_of_ratio {X Y : Scheme.{u}} (f : X ⟶ Y)
    {x : X} {a : Y.presheaf.stalk (f x)} {t : X.presheaf.stalk x}
    (ht : IsUnit t)
    (ha : Ideal.span {f.stalkMap x a * t} = IsLocalRing.maximalIdeal (X.presheaf.stalk x)) :
    (IsLocalRing.maximalIdeal (Y.presheaf.stalk (f x))).map (f.stalkMap x).hom =
      IsLocalRing.maximalIdeal (X.presheaf.stalk x) := by
  have hspan : Ideal.span {f.stalkMap x a} = IsLocalRing.maximalIdeal (X.presheaf.stalk x) :=
    (Ideal.span_singleton_mul_right_unit ht (f.stalkMap x a)).symm.trans ha
  have hma : a ∈ IsLocalRing.maximalIdeal (Y.presheaf.stalk (f x)) := by
    rw [← IsLocalRing.maximalIdeal_comap (f.stalkMap x).hom]
    change f.stalkMap x a ∈ IsLocalRing.maximalIdeal (X.presheaf.stalk x)
    rw [← hspan]
    exact Ideal.mem_span_singleton_self _
  refine le_antisymm (IsLocalRing.map_maximalIdeal_le _) ?_
  rw [← hspan]
  exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (Ideal.mem_map_of_mem _ hma))

private lemma projectiveMap_of_tuple (hrepresent : RepresentabilityStatement.{u})
    (hpullback : PullbackStatement.{u}) {S : Scheme.{u}} {n : ℕ}
    (C : StandardCharts S n) (Z : Over S) (t : Tuple Z.left n) :
    ∃ (T : Tuple (projectiveSpace S n).left n) (f : Z ⟶ projectiveSpace S n),
      IsUniversal C T ∧ HasChartCoordinates C t f ∧
        Nonempty ((Scheme.Modules.pullback f.left).obj T.line.val ≅ t.line.val) := by
  obtain ⟨T, A, hT, hclass, hchart, -⟩ := hrepresent S n C
  let f := (A Z).symm t.toClass
  refine ⟨T, f, hT, hchart Z t, ?_⟩
  obtain ⟨t', ht'⟩ := hpullback f.left T
  have hc : t'.toClass = t.toClass :=
    (hclass Z f t' ht').symm.trans ((A Z).apply_symm_apply _)
  obtain ⟨et, -⟩ := Quotient.exact hc
  obtain ⟨ep, -⟩ := ht'
  exact ⟨ep ≪≫ et⟩
private abbrev sectionsOver {k : Type u} [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (F : X.Modules) (U : X.Opens) :=
  (baseScalars p U).obj ((sections U).obj F)

private abbrev scalarSection {k : Type u} [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (U : X.Opens) : CommRingCat.of k ⟶ Γ(X, U) :=
  (Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ p.appLE ⊤ U le_top

/-- On a projective chart, the coefficient of a linear combination is
the same linear combination of the pulled-back coordinates. -/
private lemma linearCombination_has_coordinate
    {k : Type u} [Field k] {X Y : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k))
    (q : Y ⟶ Spec (CommRingCat.of k)) (f : X ⟶ Y) (hf : f ≫ q = p)
    {F : X.Modules} {n : ℕ} (b : Module.Basis (Fin n) k (sectionsOver p F ⊤))
    (s₀ : Section F ⊤) (U : X.Opens) (V : Y.Opens) (h : U ≤ f ⁻¹ᵁ V)
    (a : Fin n → Γ(Y, V))
    (ha : ∀ j, restrictSection (homOfLE le_top : U ⟶ ⊤) (b j) =
      f.appLE V U h (a j) • restrictSection (homOfLE le_top : U ⟶ ⊤) s₀)
    (s : sectionsOver p F ⊤) :
    ∃ r : Γ(Y, V), restrictSection (homOfLE le_top : U ⟶ ⊤) s =
      f.appLE V U h r • restrictSection (homOfLE le_top : U ⟶ ⊤) s₀ := by
  let i : U ⟶ ⊤ := homOfLE le_top
  let G : Section F ⊤ →+ Section F U := (F.presheaf.map i.op).hom
  let r (j : Fin n) := scalarSection q V (b.repr s j) * a j
  have hcoeff (c : k) :
      X.presheaf.map i.op (scalarSection p ⊤ c) = f.appLE V U h (scalarSection q V c) := by
    let ιk := (Scheme.ΓSpecIso (CommRingCat.of k)).inv
    have h₁ : scalarSection p ⊤ ≫ X.presheaf.map i.op = scalarSection p U :=
      (Category.assoc ..).trans (congrArg (fun ψ ↦ ιk ≫ ψ)
        (p.appLE_map (show (⊤ : X.Opens) ≤ p ⁻¹ᵁ ⊤ from le_top) i.op))
    have h₂ : scalarSection q V ≫ f.appLE V U h = scalarSection p U := by
      refine (Category.assoc ..).trans (congrArg (fun ψ ↦ ιk ≫ ψ) ?_)
      refine (Scheme.Hom.appLE_comp_appLE f q ⊤ V U
        (show V ≤ q ⁻¹ᵁ ⊤ from le_top) h).trans ?_
      exact congrArg (fun g : X ⟶ Spec (CommRingCat.of k) ↦ g.appLE ⊤ U le_top) hf
    exact congrArg (fun φ : CommRingCat.of k ⟶ Γ(X, U) ↦ φ c) (h₁.trans h₂.symm)
  have eq (j : Fin n) : G ((b.repr s j) • b j) =
      f.appLE V U h (r j) • G s₀ := by
    let bj : Section F ⊤ := b j
    let c := b.repr s j
    change G (scalarSection p ⊤ c • bj) =
      f.appLE V U h (scalarSection q V c * a j) • G s₀
    have h₁ := F.map_smul i (scalarSection p ⊤ c) bj
    have h₂ : G bj = f.appLE V U h (a j) • G s₀ := ha j
    calc
      _ = X.presheaf.map i.op (scalarSection p ⊤ c) • G bj := h₁
      _ = f.appLE V U h (scalarSection q V c) • (f.appLE V U h (a j) • G s₀) :=
        congrArg₂ (fun (a : Γ(X, U)) (t : Section F U) ↦ a • t) (hcoeff c) h₂
      _ = _ := by rw [map_mul, mul_smul]
  refine ⟨∑ j, r j, ?_⟩
  change G s = f.appLE V U h (∑ j, r j) • G s₀
  calc
    G s = G (∑ j, b.repr s j • b j) := congrArg (fun z : sectionsOver p F ⊤ ↦ G z)
      (b.sum_repr s).symm
    _ = ∑ j, G (b.repr s j • b j) := map_sum G _ _
    _ = _ := by simp_rw [eq, map_sum, Finset.sum_smul]

private lemma chart_linearCombination
    {k : Type u} [Field k] {Z : Scheme.{u}} (p : Z ⟶ Spec (CommRingCat.of k))
    {n : ℕ} (C : StandardCharts (Spec (CommRingCat.of k)) n)
    (t : Tuple Z n) (f : Over.mk p ⟶ projectiveSpace (Spec (CommRingCat.of k)) n)
    (hchart : HasChartCoordinates C t f)
    (b : Module.Basis (Fin (n + 1)) k (sectionsOver p t.line.val ⊤))
    (hb : ∀ i, (show Section t.line.val ⊤ from b i) = t.sectionAt i)
    (i : Fin (n + 1)) (s : sectionsOver p t.line.val ⊤) :
    let U := nonvanishing (t.sectionAt i)
    ∃ (h : U = f.left ⁻¹ᵁ C.opens i) (r : Γ((projectiveSpace (Spec (CommRingCat.of k)) n).left, C.opens i)),
      restrictSection (M := t.line.val) (homOfLE le_top : U ⟶ ⊤) s =
        f.left.appLE (C.opens i) U h.le r •
          restrictSection (M := t.line.val) (homOfLE le_top : U ⟶ ⊤) (t.sectionAt i) := by
  obtain ⟨h, hh⟩ := hchart i
  refine ⟨h, ?_⟩
  apply linearCombination_has_coordinate p _ f.left (Over.w f) b
    (t.sectionAt i) (nonvanishing (t.sectionAt i)) (C.opens i) h.le (C.coord i) _ s
  intro j
  let U := nonvanishing (t.sectionAt i)
  exact (congrArg (fun a : Section t.line.val ⊤ ↦
    restrictSection (homOfLE le_top : U ⟶ ⊤) a) (hb j)).trans (hh j)

private lemma residueFieldMap_surjective_of_comp_toSpec
    {k : Type u} [Field k] {X Y : Scheme.{u}} (q : Y ⟶ Spec (CommRingCat.of k))
    (f : X ⟶ Y) (x : X)
    (hscalar : Function.Surjective
      ((Scheme.Spec.residueFieldIsoOfField ((f ≫ q) x)).inv ≫ (f ≫ q).residueFieldMap x)) :
    Function.Surjective (f.residueFieldMap x) := by
  intro z
  obtain ⟨a, ha⟩ := hscalar z
  rw [Scheme.residueFieldMap_comp] at ha
  exact ⟨(q.residueFieldMap (f x)) ((Scheme.Spec.residueFieldIsoOfField ((f ≫ q) x)).inv a), ha⟩
open private modificationQuotient pointModule PointSections from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CurveDivisorDegree

private lemma exists_basis_nonzero_residue {k : Type u} [Field k] {X : Scheme.{u}}
    [IsIntegral X] (p : X ⟶ Spec (CommRingCat.of k)) {D : CartierDiv X} {n : ℕ}
    (b : Module.Basis (Fin n) k (sectionsOver p (fractionalModel D) ⊤))
    (x : X) {g : X.functionFieldˣ} (hg : equationClass x g = D.toMul.val ⟨x, trivial⟩)
    (s : Section (fractionalModel D) ⊤) (hs : residueOfSection hg s (by trivial) ≠ 0) :
    ∃ j, residueOfSection hg (b j) (by trivial) ≠ 0 := by
  let φ := (baseScalars p ⊤).map ((sections ⊤).map (modificationQuotient hg))
  have hs' : φ s ≠ 0 := by
    intro he
    exact hs (congrArg (fun t : sectionsOver p (pointModule x) ⊤ ↦
      (show PointSections x ⊤ from t) ⟨x, trivial⟩ ⟨rfl⟩) he)
  by_contra! h
  have hb (j : Fin n) : φ (b j) = 0 := by
    change (fun (y : (⊤ : X.Opens)) (hy : PLift (y.1 = x)) ↦
      residueOfSection hg (b j) (hy.down ▸ y.2)) = 0
    funext y hy
    obtain ⟨y, hyU⟩ := y
    have e : y = x := hy.down
    subst y
    exact h j
  apply hs'
  change φ (show sectionsOver p (fractionalModel D) ⊤ from s) = 0
  rw [← b.sum_repr (show sectionsOver p (fractionalModel D) ⊤ from s), map_sum]
  simp [map_smul, hb]

private lemma coordinate_of_scaled_restrictions {X : Scheme.{u}} [IsIntegral X]
    {D : CartierDiv X} {x : X} {W : X.Opens} (hx : x ∈ W) (r : Γ(X, W))
    {g : X.functionFieldˣ} (hg : equationClass x g = D.toMul.val ⟨x, trivial⟩)
    (s t : Section (fractionalModel D) ⊤)
    (h : restrictSection (M := fractionalModel D) (homOfLE le_top : W ⟶ ⊤) s =
      r • restrictSection (M := fractionalModel D) (homOfLE le_top : W ⟶ ⊤) t) :
    coordinate hg (fractionalValue s ⟨x, trivial⟩) (s.prop ⟨x, trivial⟩) =
      X.presheaf.germ W x hx r * coordinate hg (fractionalValue t ⟨x, trivial⟩) (t.prop ⟨x, trivial⟩) := by
  apply coordinate_eq
  have ha := congrArg (fun z : FractionalSection D W ↦ fractionalValue z ⟨x, hx⟩) h
  change fractionalValue s ⟨x, trivial⟩ = sectionInField ⟨x, hx⟩ r *
    fractionalValue t ⟨x, trivial⟩ at ha
  let c := coordinate hg (fractionalValue t ⟨x, trivial⟩) (t.prop ⟨x, trivial⟩)
  have hc : fractionalValue t ⟨x, trivial⟩ =
      (↑g⁻¹ : X.functionField) * algebraMap (X.presheaf.stalk x) X.functionField c :=
    coordinate_spec hg _ _
  change fractionalValue s ⟨x, trivial⟩ = (↑g⁻¹ : X.functionField) *
    algebraMap (X.presheaf.stalk x) X.functionField (X.presheaf.germ W x hx r * c)
  calc
    _ = sectionInField ⟨x, hx⟩ r * fractionalValue t ⟨x, trivial⟩ := ha
    _ = sectionInField ⟨x, hx⟩ r * ((↑g⁻¹ : X.functionField) *
      algebraMap (X.presheaf.stalk x) X.functionField c) :=
      congrArg (fun z ↦ sectionInField ⟨x, hx⟩ r * z) hc
    _ = _ := by rw [map_mul, sectionInField, RingHom.comp_apply]; ac_rfl

private lemma germ_appLE_eq_stalkMap {X Y : Scheme.{u}} (f : X ⟶ Y)
    {V : Y.Opens} {U : X.Opens} (h : U ≤ f ⁻¹ᵁ V) {x : X} (hx : x ∈ U)
    (r : Γ(Y, V)) :
    X.presheaf.germ U x hx (f.appLE V U h r) =
      f.stalkMap x (Y.presheaf.germ V (f x) (h hx) r) := by
  exact (X.presheaf.germ_res_apply (homOfLE h) x hx (f.app V r)).trans
    (f.germ_stalkMap_apply V x (h hx) r).symm

private lemma residueFieldMap_surjective_over_closedPoint {k : Type u} [Field k] [IsAlgClosed k]
    (X : NormalProperCurve k) {Y : Scheme.{u}} (q : Y ⟶ Spec (CommRingCat.of k))
    (f : X.scheme ⟶ Y) (hf : f ≫ q = X.structureMap)
    (x : X.scheme) (hx : IsClosed ({x} : Set X.scheme)) :
    Function.Surjective (f.residueFieldMap x) := by
  letI := Specs.SchemeFoundations.CurveDivisorDegree.residueAlgebra X x
  letI := CurveDivisorDegree.residueFieldFinite X x hx
  have hρ : Function.Surjective (algebraMap k (X.scheme.residueField x)) :=
    IsAlgClosed.algebraMap_bijective_of_isIntegral.surjective
  let op (g : X.scheme ⟶ Spec (CommRingCat.of k)) :=
    (Scheme.Spec.residueFieldIsoOfField (g x)).inv ≫ g.residueFieldMap x
  have hscalar : CommRingCat.ofHom (algebraMap k (X.scheme.residueField x)) = op (f ≫ q) :=
    (X.structureMap.residueFieldIsoOfField_inv_residueFieldMap x).symm.trans
      (congrArg op hf.symm)
  apply residueFieldMap_surjective_of_comp_toSpec q f x
  intro z
  obtain ⟨a, ha⟩ := hρ z
  exact ⟨a, (congrArg (fun h : CommRingCat.of k ⟶ X.scheme.residueField x ↦
    h a) hscalar).symm.trans ha⟩

private lemma nonzero_residue_in_basis_at_point {k : Type u} [Field k] [IsAlgClosed k]
    (X : NormalProperCurve k) [Smooth X.structureMap] (hp : IsProjectiveOver X.structureMap)
    (rr : RiemannRochStatement.{u}) (K : CartierDiv X.scheme)
    (hK : Nonempty (associatedModule K ≅ relativeDifferentialForms X.structureMap 1))
    (D : CartierDiv X.scheme) (hD : 2 * (genus X.structureMap : ℤ) ≤ cartierDegree X.structureMap D)
    {n : ℕ} (b : Module.Basis (Fin n) k (sectionsOver X.structureMap (fractionalModel D) ⊤))
    (x : X.scheme) (hx : coheight x = 1) {V : X.scheme.Opens} (hxV : x ∈ V)
    {g : X.scheme.functionFieldˣ} (hg : HasEquation D V g) :
    ∃ j, residueOfSection (hg ⟨x, hxV⟩).symm (b j) (by trivial) ≠ 0 := by
  obtain ⟨s, hs⟩ := exists_section_nonzero_residue X x hx (toWeil_sub_point X D x hx)
    (h0_sub_point_lt X hp rr K hK D hD x hx) hxV hg
  exact exists_basis_nonzero_residue X.structureMap b x (hg ⟨x, hxV⟩).symm s hs


private abbrev sectionCoefficient {Z : Scheme.{u}} [IsIntegral Z] {D : CartierDiv Z}
    {x : Z} {g : Z.functionFieldˣ} (hg : equationClass x g = D.toMul.val ⟨x, trivial⟩)
    (s : Section (fractionalModel D) ⊤) : Z.presheaf.stalk x :=
  coordinate hg (fractionalValue s ⟨x, trivial⟩) (s.prop ⟨x, trivial⟩)

private lemma fractionalSections_finite {k : Type u} [Field k]
    (X : NormalProperCurve k) (D : CartierDiv X.scheme) :
    Module.Finite k (sectionsOver X.structureMap (fractionalModel D) ⊤) := by
  let p := X.structureMap
  letI : Module.Finite k (HSheaf p (associatedModule D) 0) :=
    (CurveDivisorDegree.finiteCohomology X _
      (FiniteTwistPresentations.lineBundle_coherent _
        (CartierAndWeilDivisors.associatedLine X.scheme D))).1 0
  let E := ((baseCohomologyValue p ⊤ 0).mapIso (fractionalModelIso D)).symm ≪≫
    globalSectionsIso p (fractionalModel D)
  exact Module.Finite.of_surjective E.toLinearEquiv.toLinearMap E.toLinearEquiv.surjective

/-- Every basis contains a section with nonzero residue at each closed point.
Since the curve has a closed point, the basis has positive cardinality. -/
private lemma fractionalBasis_generates_at_closedPoints {k : Type u} [Field k] [IsAlgClosed k]
    (X : NormalProperCurve k) [Smooth X.structureMap] (hp : IsProjectiveOver X.structureMap)
    (rr : RiemannRochStatement.{u}) (K : CartierDiv X.scheme)
    (hK : Nonempty (associatedModule K ≅ relativeDifferentialForms X.structureMap 1))
    (D : CartierDiv X.scheme) (hD : 2 * (genus X.structureMap : ℤ) ≤ cartierDegree X.structureMap D)
    (V : X.scheme → X.scheme.Opens) (hxV : ∀ x, x ∈ V x)
    (g : X.scheme → X.scheme.functionFieldˣ) (hg : ∀ x, HasEquation D (V x) (g x)) :
    ∃ (n : ℕ) (b : Module.Basis (Fin (n + 1)) k
      (sectionsOver X.structureMap (fractionalModel D) ⊤)),
      ∀ x ∈ closedPoints X.scheme, ∃ j, IsUnit (sectionCoefficient ((hg x) ⟨x, hxV x⟩).symm (b j)) := by
  classical
  letI : JacobsonSpace X.scheme := LocallyOfFiniteType.jacobsonSpace X.structureMap
  let G := sectionsOver X.structureMap (fractionalModel D) ⊤
  letI : Module.Finite k G := fractionalSections_finite X D
  have hb (m : ℕ) (b : Module.Basis (Fin m) k G) (x : X.scheme)
      (hx : x ∈ closedPoints X.scheme) :
      ∃ j, IsUnit (sectionCoefficient ((hg x) ⟨x, hxV x⟩).symm (b j)) := by
    obtain ⟨j, hj⟩ := nonzero_residue_in_basis_at_point X hp rr K hK D hD b x
      (coheight_of_closedPoint X hx) (hxV x) (hg x)
    exact ⟨j, (IsLocalRing.residue_ne_zero_iff_isUnit
      (sectionCoefficient ((hg x) ⟨x, hxV x⟩).symm (b j))).mp hj⟩
  obtain ⟨x, -, hx⟩ := nonempty_inter_closedPoints (Set.univ_nonempty (α := X.scheme))
    isClosed_univ.isLocallyClosed
  obtain ⟨j, -⟩ := hb _ (Module.finBasis k G) x hx
  let n := Module.finrank k G - 1
  have hn : Module.finrank k G = n + 1 := by
    have hpos : 0 < Module.finrank k G := Nat.zero_lt_of_lt j.isLt
    dsimp [n]
    omega
  exact ⟨n, Module.finBasisOfFinrankEq k G hn, hb _ _⟩

private def tupleOfBasis {k : Type u} [Field k] {Z : Scheme.{u}}
    {p : Z ⟶ Spec (CommRingCat.of k)} {n : ℕ} (L : LineBundle Z)
    (b : Module.Basis (Fin (n + 1)) k (sectionsOver p L.val ⊤))
    (hgen : Generates L.val (fun i : ULift.{u} (Fin (n + 1)) ↦ b i.down)) : Tuple Z n where
  line := L
  sectionAt i := b i
  generates := hgen

private lemma fractional_chart_ratios {k : Type u} [Field k] {Z : Scheme.{u}}
    [IsIntegral Z] (p : Z ⟶ Spec (CommRingCat.of k)) (D : CartierDiv Z)
    (g : Z → Z.functionFieldˣ) (hg : ∀ x, equationClass x (g x) = D.toMul.val ⟨x, trivial⟩)
    {n : ℕ} (C : StandardCharts (Spec (CommRingCat.of k)) n)
    (b : Module.Basis (Fin (n + 1)) k (sectionsOver p (fractionalModel D) ⊤))
    (hM : IsLineBundle (fractionalModel D))
    (hgen : Generates (fractionalModel D) (fun i : ULift.{u} (Fin (n + 1)) ↦ b i.down))
    (f : Over.mk p ⟶ projectiveSpace (Spec (CommRingCat.of k)) n)
    (hchart : HasChartCoordinates C
      (tupleOfBasis (p := p) (n := n) (⟨fractionalModel D, hM⟩ : LineBundle Z) b hgen) f)
    (i : Fin (n + 1)) (v : sectionsOver p (fractionalModel D) ⊤) :
    let B := projectiveSpace (Spec (CommRingCat.of k)) n
    let f' : Z ⟶ B.left := f.left
    ∃ r : Γ(B.left, C.opens i), ∀ (x : Z) (hx : f' x ∈ C.opens i),
      sectionCoefficient (hg x) v =
        f'.stalkMap x (B.left.presheaf.germ (C.opens i) (f' x) hx r) *
          sectionCoefficient (hg x) (b i) := by
  let t := tupleOfBasis (p := p) (n := n) (⟨fractionalModel D, hM⟩ : LineBundle Z) b hgen
  have h : HasChartCoordinates C t f := hchart
  obtain ⟨he, r, hr⟩ := chart_linearCombination p C t f h b (fun _ ↦ rfl) i v
  refine ⟨r, fun x hx ↦ ?_⟩
  let U := nonvanishing (t.sectionAt i)
  have hxU : x ∈ U := by
    change x ∈ nonvanishing (t.sectionAt i)
    exact he.symm ▸ (show x ∈ f.left ⁻¹ᵁ C.opens i from hx)
  let a := f.left.appLE (C.opens i) U he.le r
  have h₁ : sectionCoefficient (hg x) v =
      Z.presheaf.germ U x hxU a * sectionCoefficient (hg x) (b i) :=
    coordinate_of_scaled_restrictions hxU a (hg x) v (b i) hr
  exact h₁.trans (congrArg (fun z : Z.presheaf.stalk x ↦ z * sectionCoefficient (hg x) (b i))
    (germ_appLE_eq_stalkMap (X := Z) f.left he.le hxU r))

private lemma fractionalBundle_veryAmple
    {k : Type u} [Field k] [IsAlgClosed k]
    (X : NormalProperCurve k) [Smooth X.structureMap] (hp : IsProjectiveOver X.structureMap)
    (rr : RiemannRochStatement.{u}) (K : CartierDiv X.scheme)
    (hK : Nonempty (associatedModule K ≅ relativeDifferentialForms X.structureMap 1))
    (D : CartierDiv X.scheme)
    (hD : 2 * (genus X.structureMap : ℤ) + 1 ≤ cartierDegree X.structureMap D)
    (L : LineBundle X.scheme) (e : fractionalModel D ≅ L.val) :
    IsVeryAmple X.structureMap L := by
  classical
  let p := X.structureMap
  let Z := X.scheme
  let M := fractionalModel D
  letI : JacobsonSpace Z := LocallyOfFiniteType.jacobsonSpace p
  have hM : IsLineBundle M := by
    intro x
    obtain ⟨U, hxU, ⟨a⟩⟩ := L.property x
    exact ⟨U, hxU, ⟨(Scheme.Modules.restrictFunctor U.ι).mapIso e ≪≫ a⟩⟩
  let N : LineBundle Z := ⟨M, hM⟩
  choose W hxW g hg using (fun x : Z ↦ CartierAndWeilDivisors.exists_equation D x)
  let c (x : Z) (s : Section M ⊤) : Z.presheaf.stalk x :=
    sectionCoefficient ((hg x) ⟨x, hxW x⟩).symm s
  obtain ⟨n, b, hb⟩ := fractionalBasis_generates_at_closedPoints X hp rr K hK D
    (by omega) W hxW g hg
  have hnv (x : Z) (j : Fin (n + 1)) (hj : IsUnit (c x (b j))) :
      x ∈ nonvanishing (M := M) (b j) :=
    nonvanishing_of_unit_coordinate (E := D) N (Iso.refl M) (hxW x) (hg x) (b j) (c x (b j)) hj
      (coordinate_spec ((hg x) ⟨x, hxW x⟩).symm _ _)
  have hgen : Generates M (fun i : ULift.{u} (Fin (n + 1)) ↦ b i.down) :=
    generates_of_closedPoints N _ (fun x hx ↦ by
      obtain ⟨j, hj⟩ := hb x hx
      exact ⟨ULift.up j, hnv x j hj⟩)
  let t := tupleOfBasis (p := p) (n := n) N b hgen
  obtain ⟨C⟩ := RelativeProjectiveSpace.standardCharts (Spec (CommRingCat.of k)) n
  obtain ⟨q, f, hq, hchart, ⟨ep⟩⟩ := projectiveMap_of_tuple
    RepresentableProjectivePoints.representability RepresentableProjectivePoints.pullbackTuple
    C (Over.mk p) t
  let B := projective k n
  let f₀ : Z ⟶ B.left := f.left
  have hf : f₀ ≫ B.hom = p := Over.w f
  letI : IsProper B.hom := ProperProjectiveSpace.isProper (Spec (CommRingCat.of k)) n
  letI : IsProper (f₀ ≫ B.hom) := hf.symm ▸ X.proper
  letI : IsProper f₀ := IsProper.of_comp f₀ B.hom
  have hframe (x : Z) (hx : x ∈ closedPoints Z) :
      ∃ i, f₀ x ∈ C.opens i ∧ IsUnit (c x (b i)) := by
    obtain ⟨j, hj⟩ := hb x hx
    obtain ⟨h, -⟩ := hchart j
    have hm : x ∈ nonvanishing (t.sectionAt j) := hnv x j hj
    have he : x ∈ f₀ ⁻¹ᵁ C.opens j := h ▸ hm
    exact ⟨j, he, hj⟩
  have hratio := fractional_chart_ratios p D g (fun x ↦ ((hg x) ⟨x, hxW x⟩).symm)
    C b hM hgen f hchart
  have hsep (x : Z) (hx : x ∈ closedPoints Z) (y : Z) (hy : y ∈ closedPoints Z) (hne : x ≠ y) :
      ∃ v : Section M ⊤, ¬ IsUnit (c x v) ∧ IsUnit (c y v) := by
    obtain ⟨v, hvx, hvy⟩ := exists_section_separating_closedPoints X hp rr K hK D hD
      x y (coheight_of_closedPoint X hx) (coheight_of_closedPoint X hy) hne
      (hxW x) (hxW y) (hg x) (hg y)
    exact ⟨v, fun h ↦ ((IsLocalRing.residue_ne_zero_iff_isUnit (c x v)).mpr h) hvx,
      (IsLocalRing.residue_ne_zero_iff_isUnit (c y v)).mp hvy⟩
  have hinj : Set.InjOn f₀ (closedPoints Z) :=
    closedPoints_injective_of_ratios f₀ C.opens c (fun j ↦ b j) hframe hsep hratio
  have hmax (x : Z) (hx : x ∈ closedPoints Z) :
      (IsLocalRing.maximalIdeal (B.left.presheaf.stalk (f₀ x))).map (f₀.stalkMap x).hom =
        IsLocalRing.maximalIdeal (Z.presheaf.stalk x) := by
    obtain ⟨i, hxC, hu⟩ := hframe x hx
    obtain ⟨v, hv⟩ := exists_section_generating_maximalIdeal X hp rr K hK D hD
      x (coheight_of_closedPoint X hx) (hxW x) (hg x)
    change Ideal.span (Set.singleton (c x v)) = _ at hv
    obtain ⟨r, hr⟩ := hratio i v
    have he : c x v = f₀.stalkMap x (B.left.presheaf.germ (C.opens i) (f₀ x) hxC r) *
        c x (b i) := hr x hxC
    exact map_maximalIdeal_of_ratio f₀ hu (he ▸ hv)
  have hclosed := closedImmersion_of_closedPointConditions X.isCurve.2.2.2 f₀ hinj
    (fun x hx ↦ residueFieldMap_surjective_over_closedPoint X B.hom f₀ hf x hx) hmax
  exact ⟨n, C, q, f, hq, hclosed, ⟨ep ≪≫ e⟩⟩

theorem veryAmple_of_degree_ge_conditional (rr : RiemannRochStatement.{u}) : VeryAmpleDegree.{u} := by
  intro k _ _ Y _ p _ hp hd L hL
  letI := proper_of_projective p hp
  let X := asNormalProperCurve p hd
  letI : Smooth X.structureMap := inferInstanceAs (Smooth p)
  obtain ⟨K, hK⟩ := CartierPicard.representsLineBundles X.scheme
    ⟨relativeDifferentialForms p 1, canonical_isLineBundle p hp hd⟩
  obtain ⟨D, ⟨e⟩⟩ := CartierPicard.representsLineBundles X.scheme L
  have hD : 2 * (genus X.structureMap : ℤ) + 1 ≤ cartierDegree X.structureMap D :=
    (degree_eq_cartierDegree X L D e) ▸ hL
  exact fractionalBundle_veryAmple X hp rr K hK D hD L (fractionalModelIso D ≪≫ e)

end ProjectiveCoordinates

end

end SchemeFoundations.VeryAmpleDegreeOnCurves

universe v8_closure_fda36e49ffd90c7c_u0
theorem _root_.«SchemeFoundations».«VeryAmpleDegreeOnCurves».«canonicalDegreeAndRiemannRoch» : _root_.«Specs».«SchemeFoundations».«VeryAmpleDegreeOnCurves».«CanonicalDegreeAndRiemannRoch».{v8_closure_fda36e49ffd90c7c_u0} :=
  @_root_.«SchemeFoundations».«VeryAmpleDegreeOnCurves».«canonicalDegreeAndRiemannRoch_conditional».{v8_closure_fda36e49ffd90c7c_u0} (@_root_.«SchemeFoundations».«CurveRiemannRoch».«riemannRoch».{v8_closure_fda36e49ffd90c7c_u0})
theorem _root_.«SchemeFoundations».«VeryAmpleDegreeOnCurves».«globallyGenerated_of_degree_ge» : _root_.«Specs».«SchemeFoundations».«VeryAmpleDegreeOnCurves».«GlobalGenerationDegree».{v8_closure_fda36e49ffd90c7c_u0} :=
  @_root_.«SchemeFoundations».«VeryAmpleDegreeOnCurves».«globallyGenerated_of_degree_ge_conditional».{v8_closure_fda36e49ffd90c7c_u0} (@_root_.«SchemeFoundations».«CurveRiemannRoch».«riemannRoch».{v8_closure_fda36e49ffd90c7c_u0})
theorem _root_.«SchemeFoundations».«VeryAmpleDegreeOnCurves».«veryAmple_of_degree_ge» : _root_.«Specs».«SchemeFoundations».«VeryAmpleDegreeOnCurves».«VeryAmpleDegree».{v8_closure_fda36e49ffd90c7c_u0} :=
  @_root_.«SchemeFoundations».«VeryAmpleDegreeOnCurves».«veryAmple_of_degree_ge_conditional».{v8_closure_fda36e49ffd90c7c_u0} (@_root_.«SchemeFoundations».«CurveRiemannRoch».«riemannRoch».{v8_closure_fda36e49ffd90c7c_u0})
