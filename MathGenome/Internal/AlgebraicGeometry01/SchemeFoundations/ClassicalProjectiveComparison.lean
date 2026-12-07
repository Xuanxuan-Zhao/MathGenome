import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.ClassicalProjectiveComparison
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ClassicalProjectiveSets
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProjectiveDehomogenization
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProjectiveNullstellensatz
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProjHomogeneousQuotients
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.FiniteTypeClosedPoints
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ReducedClosedSubschemes
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
import Mathlib.RingTheory.LocalProperties.Reduced
import Mathlib.RingTheory.MvPolynomial.Ideal

namespace SchemeFoundations.ClassicalProjectiveComparison

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open MvPolynomial HomogeneousLocalization
open Specs.SchemeFoundations.ClassicalProjectiveComparison
open Specs.SchemeFoundations.ClassicalProjectiveSets (Point ProjectiveIdeal vanishingIdeal
  zeroLocus zariskiTopology chartIdeal coordinateOpen chartCoordinates)
open Specs.SchemeFoundations.ClassicalProjectiveCharts (Points regularFunctions IsRegular)
open Specs.SchemeFoundations.ProjectiveDehomogenization (PolynomialRing Coordinates DegreeZero
  ratios dehomogenize)
open Specs.SchemeFoundations.ProjHomogeneousQuotients (quotientPiece quotientHom quotientMapValue)

universe u

noncomputable section

set_option linter.style.haveILetI false

attribute [local instance] MvPolynomial.gradedAlgebra

variable {k : Type u} [Field k] {n : ℕ}
local instance : TopologicalSpace (Point k n) := zariskiTopology k n

def projectiveSubscheme : ProjectiveSubschemeType.{u} :=
  @Specs.SchemeFoundations.ClassicalProjectiveComparison.projectiveSubscheme

def inclusion : InclusionType.{u} :=
  @Specs.SchemeFoundations.ClassicalProjectiveComparison.inclusion

private theorem quotientProj_reduced (J : ProjectiveIdeal k n) (hJ : J.toIdeal.IsRadical) :
    AlgebraicGeometry.IsReduced (quotientProj J) := by
  letI : _root_.IsReduced (PolynomialRing k n ⧸ J.toIdeal) :=
    (Ideal.isRadical_iff_quotient_reduced _).mp hJ
  constructor
  intro U
  change _root_.IsReduced
    (ProjectiveSpectrum.StructureSheaf.sectionsSubring (𝒜 := quotientPiece J) (op U))
  constructor
  intro s hs
  apply Subtype.ext
  funext x
  let x' : ProjectiveSpectrum (quotientPiece J) := x.val
  letI : _root_.IsReduced (LocalRingAt x') :=
    isReduced_of_injective (algebraMap _ _) (HomogeneousLocalization.val_injective _)
  exact (hs.map (RingHom.comp (Pi.evalRingHom _ x)
    (ProjectiveSpectrum.StructureSheaf.sectionsSubring (𝒜 := quotientPiece J) (op U)).subtype)).eq_zero

theorem subschemeProperties : SubschemeProperties.{u} := by
  intro k _ _ n W hW
  obtain ⟨_, hrad, hzero⟩ := (ProjectiveNullstellensatz.closedSetCorrespondence.1 W hW)
  exact ⟨hzero, ProjHomogeneousQuotients.closedImmersion (vanishingIdeal W),
    quotientProj_reduced _ hrad⟩

private def ambientChartRing (i : Fin (n + 1)) : Coordinates k i ≃+* DegreeZero k i :=
  (ProjectiveDehomogenization.chartEquiv k i).toRingEquiv

private theorem chartPresentation_surjective (J : ProjectiveIdeal k n) (i : Fin (n + 1)) :
    Function.Surjective (chartPresentation J i) := by
  obtain ⟨e, he⟩ := ProjHomogeneousQuotients.chartRingQuotient J
    (isHomogeneous_X k i)
  have h : Function.Surjective (Away.map (quotientHom J) (X i)) := by
    rw [← he]
    exact e.surjective.comp Ideal.Quotient.mk_surjective
  exact h.comp (ProjectiveDehomogenization.ratiosBijective k i).surjective

private theorem chartPresentation_ker (J : ProjectiveIdeal k n) (i : Fin (n + 1)) :
    RingHom.ker (chartPresentation J i) = chartIdeal i J := by
  obtain ⟨e, he⟩ := ProjHomogeneousQuotients.chartRingQuotient J
    (isHomogeneous_X k i)
  ext q
  change Away.map (quotientHom J) (X i) (ratios k i q) = 0 ↔ _
  rw [← he, RingHom.comp_apply]
  change e (Ideal.Quotient.mk _ (ratios k i q)) = 0 ↔ _
  rw [map_eq_zero_iff e e.injective, Ideal.Quotient.eq_zero_iff_mem]
  change ratios k i q ∈
    (J.toIdeal.map (algebraMap (PolynomialRing k n)
      (Specs.SchemeFoundations.ProjectiveDehomogenization.Localized k i))).comap
        (algebraMap (DegreeZero k i) _) ↔ _
  rw [ProjectiveDehomogenization.localizedIdealChart k i J.toIdeal J.isHomogeneous]
  change q ∈ ((chartIdeal i J).map (ratios k i).toRingHom).comap (ratios k i).toRingHom ↔ _
  rw [Ideal.comap_map_of_bijective (ratios k i).toRingHom
    (ProjectiveDehomogenization.ratiosBijective k i)]

private theorem chartPresentation_reduced (J : ProjectiveIdeal k n) (hJ : J.toIdeal.IsRadical)
    (i : Fin (n + 1)) :
    _root_.IsReduced (Away (quotientPiece J) (quotientHom J (X i))) := by
  letI : _root_.IsReduced (PolynomialRing k n ⧸ J.toIdeal) :=
    (Ideal.isRadical_iff_quotient_reduced _).mp hJ
  exact isReduced_of_injective (algebraMap _ _) (HomogeneousLocalization.val_injective _)

set_option backward.isDefEq.respectTransparency false in
theorem chartComparison : ChartComparison.{u} := by
  intro k _ _ n W _ i
  change (chartIdeal i (vanishingIdeal W)).IsRadical ∧ _
  let J := vanishingIdeal W
  have hJ := (ProjectiveNullstellensatz.vanishingIdeal_isSaturated_radical W).2
  have h := chartPresentation_ker J i
  have hsurj := chartPresentation_surjective J i
  letI := chartPresentation_reduced J hJ i
  let e := (Ideal.quotEquivOfEq h.symm).trans
    ((chartPresentation J i).quotientKerEquivOfSurjective hsurj)
  have he : e.toRingHom.comp (Ideal.Quotient.mk (chartIdeal i J)) = chartPresentation J i := by
    apply RingHom.ext
    intro q
    rfl
  refine ⟨h ▸ (RingHom.ker_isRadical_iff_reduced_of_surjective hsurj).mpr inferInstance,
    e, he, ?_⟩
  let m := Away.map (quotientHom J) (X i)
  let q := e.symm.toRingHom.comp m
  let c := Scheme.Spec.mapIso e.toCommRingCatIso.symm.op ≪≫
    (Proj.basicOpenIsoSpec (quotientPiece J) (quotientHom J (X i))
      ((quotientHom J).map_mem (isHomogeneous_X k i)) Nat.one_pos).symm
  refine ⟨c, q, ?_, ?_⟩
  · apply RingHom.ext
    intro a
    have ha : e (Ideal.Quotient.mk (chartIdeal i J) a) = m (ratios k i a) :=
      DFunLike.congr_fun he a
    change e.symm (m (ratios k i a)) = Ideal.Quotient.mk (chartIdeal i J) a
    rw [← ha, e.symm_apply_apply]
  · simp only [c, Iso.trans_hom, Category.assoc]
    change Spec.map (CommRingCat.ofHom e.symm.toRingHom) ≫
        Proj.awayι (quotientPiece J) (quotientHom J (X i))
          ((quotientHom J).map_mem (isHomogeneous_X k i)) Nat.one_pos ≫
        Proj.map (quotientHom J) (Specs.SchemeFoundations.ProjHomogeneousQuotients.irrelevant_le_map J)
      = _
    rw [Proj.awayι_comp_map (quotientHom J) _ Nat.one_pos (X i) (isHomogeneous_X k i),
      ← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp]

private def scalarToDegreeZero (k : Type u) [Field k] (n : ℕ) :
    k →+* grading k n 0 where
  toFun c := ⟨C c, isHomogeneous_C _ _⟩
  map_zero' := Subtype.ext C.map_zero
  map_one' := Subtype.ext C.map_one
  map_add' _ _ := Subtype.ext (C.map_add _ _)
  map_mul' _ _ := Subtype.ext (C.map_mul _ _)

private def ambientStructure (k : Type u) [Field k] (n : ℕ) :
    ambient k n ⟶ Spec (CommRingCat.of k) :=
  Proj.toSpecZero (grading k n) ≫ Spec.map (CommRingCat.ofHom (scalarToDegreeZero k n))

private theorem ambientLocallyOfFiniteType (k : Type u) [Field k] (n : ℕ) :
    LocallyOfFiniteType (ambientStructure k n) := by
  have hzero : Function.Surjective (scalarToDegreeZero k n) := by
    intro x
    have hx : (x : PolynomialRing k n).IsHomogeneous 0 := x.property
    exact ⟨(x : PolynomialRing k n).coeff 0, Subtype.ext
      ((totalDegree_eq_zero_iff_eq_C.mp ((totalDegree_zero_iff_isHomogeneous _).mpr hx)).symm)⟩
  haveI : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (scalarToDegreeZero k n))) :=
    HasRingHomProperty.Spec_iff.mpr (RingHom.FiniteType.of_surjective _ hzero)
  haveI : Algebra.FiniteType (grading k n 0) (PolynomialRing k n) := by
    apply RingHom.finiteType_algebraMap.mp
    apply RingHom.FiniteType.of_comp_finiteType (f := scalarToDegreeZero k n)
    exact RingHom.finiteType_algebraMap.mpr (inferInstanceAs
      (Algebra.FiniteType k (PolynomialRing k n)))
  unfold ambientStructure
  infer_instance

private def ambientChart (i : Fin (n + 1)) :
    (Proj.basicOpen (grading k n) (X i)) ≃ₜ PrimeSpectrum (Coordinates k i) :=
  (TopCat.homeoOfIso (projIsoSpecTopComponent (isHomogeneous_X k i) Nat.one_pos)).trans
    (PrimeSpectrum.homeomorphOfRingEquiv (ambientChartRing i).symm)

private theorem ratioHomogeneous (i : Fin (n + 1)) {H : PolynomialRing k n} {d : ℕ}
    (hH : H.IsHomogeneous d) :
    ratios k i (dehomogenize k i H) =
      Away.mk (grading k n) (isHomogeneous_X k i) d H (by simpa using hH) := by
  apply HomogeneousLocalization.val_injective
  have hval := Away.val_mk (homogeneousSubmodule (Fin (n + 1)) k) d
    (show X i ∈ homogeneousSubmodule (Fin (n + 1)) k 1 from isHomogeneous_X k i)
    H (show H ∈ homogeneousSubmodule (Fin (n + 1)) k (d • 1) by simpa using hH)
  apply (ProjectiveDehomogenization.toLaurentBijective k i).injective
  rw [ProjectiveDehomogenization.toLaurentRatios, hval]
  have hf : Localization.mk H
      (⟨X i ^ d, ⟨d, rfl⟩⟩ : Submonoid.powers (X i : PolynomialRing k n)) =
      ProjectiveDehomogenization.fraction k i H d := by
    rw [Localization.mk_eq_mk']
    rfl
  rw [hf, ProjectiveDehomogenization.toLaurentHomogeneousFraction k i H d d hH]
  simp

private theorem ambientChart_mem (i : Fin (n + 1))
    (x : Proj.basicOpen (grading k n) (X i)) {H : PolynomialRing k n} {d : ℕ}
    (hH : H.IsHomogeneous d) :
    dehomogenize k i H ∈ (ambientChart i x).asIdeal ↔ H ∈ x.1.asHomogeneousIdeal := by
  change ratios k i (dehomogenize k i H) ∈ ProjIsoSpecTopComponent.ToSpec.carrier x ↔ _
  rw [ratioHomogeneous i hH]
  exact ProjIsoSpecTopComponent.ToSpec.mk_mem_carrier _ _

private theorem eval_dehomogenize_zero (i : Fin (n + 1)) (p : coordinateOpen (k := k) i)
    {H : PolynomialRing k n} {d : ℕ} (hH : H.IsHomogeneous d) :
    eval (chartCoordinates i p) (dehomogenize k i H) = 0 ↔ eval p.1.rep H = 0 := by
  rw [ClassicalProjectiveSets.eval_dehomogenize]
  have hp : p.1.rep i ≠ 0 := p.2
  have h : Specs.SchemeFoundations.ClassicalProjectiveSets.insertOne i (chartCoordinates i p) =
      (p.1.rep i)⁻¹ • p.1.rep := by
    funext j
    by_cases hji : j = i
    · subst j
      simp [Specs.SchemeFoundations.ClassicalProjectiveSets.insertOne, hp]
    · simp only [Specs.SchemeFoundations.ClassicalProjectiveSets.insertOne, dite_eq_right hji]
      change p.1.rep j / p.1.rep i = (p.1.rep i)⁻¹ * p.1.rep j
      rw [div_eq_mul_inv, mul_comm]
  change eval (Specs.SchemeFoundations.ClassicalProjectiveSets.insertOne i
    (chartCoordinates i p)) H = 0 ↔ _
  rw [h, ClassicalProjectiveSets.eval_smul hH, mul_eq_zero]
  simp [hp]

private theorem ambientChart_closed (i : Fin (n + 1))
    (x : Proj.basicOpen (grading k n) (X i)) :
    x.1 ∈ closedPoints (ambient k n) ↔ (ambientChart i x).asIdeal.IsMaximal := by
  letI : LocallyOfFiniteType (ambientStructure k n) := ambientLocallyOfFiniteType k n
  letI : JacobsonSpace (ambient k n) :=
    LocallyOfFiniteType.jacobsonSpace (ambientStructure k n)
  have h := (Proj.basicOpen (grading k n) (X i)).ι.isOpenEmbedding.preimage_closedPoints
  have hspec : (ambientChart i x).asIdeal.IsMaximal ↔ IsClosed ({x} : Set _) :=
    (PrimeSpectrum.isClosed_singleton_iff_isMaximal (ambientChart i x)).symm.trans (by
      have h := (ambientChart i).isClosed_image (s := {x})
      have hx : (ambientChart i) '' ({x} : Set _) = {(ambientChart i) x} := Set.image_singleton ..
      exact hx ▸ h)
  rw [hspec]
  change x ∈ ((Proj.basicOpen (grading k n) (X i)).ι ⁻¹' closedPoints (ambient k n)) ↔
    x ∈ closedPoints (Proj.basicOpen (grading k n) (X i))
  rw [h]

private theorem ambientPoint_exists (p : Point k n) :
    ∃ y : closedPoints (ambient k n),
      ∀ {d : ℕ} (H : PolynomialRing k n), H.IsHomogeneous d →
        (H ∈ y.1.asHomogeneousIdeal ↔ eval p.rep H = 0) := by
  obtain ⟨i, hi⟩ := ClassicalProjectiveSets.exists_mem_coordinateOpen p
  let f := eval (chartCoordinates i ⟨p, hi⟩)
  let q : PrimeSpectrum (Coordinates k i) := ⟨RingHom.ker f, RingHom.ker_isPrime f⟩
  let x := (ambientChart i).symm q
  have hx : x.1 ∈ closedPoints (ambient k n) := by
    apply (ambientChart_closed i x).mpr
    change (ambientChart i ((ambientChart i).symm q)).asIdeal.IsMaximal
    rw [Homeomorph.apply_symm_apply]
    exact RingHom.ker_isMaximal_of_surjective f (fun a => ⟨C a, eval_C _⟩)
  refine ⟨⟨x.1, hx⟩, fun H hH => ?_⟩
  rw [← ambientChart_mem i x hH]
  change dehomogenize k i H ∈ (ambientChart i ((ambientChart i).symm q)).asIdeal ↔ _
  rw [Homeomorph.apply_symm_apply]
  exact eval_dehomogenize_zero i ⟨p, hi⟩ hH

private theorem polynomialIrrelevant_le_span :
    (HomogeneousIdeal.irrelevant (grading k n)).toIdeal ≤
      Ideal.span (Set.range (X : Fin (n + 1) → PolynomialRing k n)) := by
  apply (HomogeneousIdeal.toIdeal_irrelevant_le _).mpr
  intro d hd x hx
  change x ∈ MvPolynomial.idealOfVars (Fin (n + 1)) k
  rw [← pow_one (MvPolynomial.idealOfVars (Fin (n + 1)) k),
    MvPolynomial.mem_pow_idealOfVars_iff]
  intro m hm
  rw [Finsupp.degree_eq_weight_one]
  exact hd.trans_eq (hx (MvPolynomial.mem_support_iff.mp hm)).symm

private theorem maximalPolynomialEvaluation [IsAlgClosed k] (i : Fin (n + 1))
    (q : PrimeSpectrum (Coordinates k i)) (hq : q.asIdeal.IsMaximal) :
    ∃ t : {j : Fin (n + 1) // j ≠ i} → k, q.asIdeal = RingHom.ker (eval t) := by
  letI := hq
  letI := Ideal.Quotient.field q.asIdeal
  let A := Coordinates k i ⧸ q.asIdeal
  haveI : FiniteDimensional k A := finite_of_finite_type_of_isJacobsonRing k A
  let e : k ≃ₐ[k] A := AlgEquiv.ofBijective (Algebra.ofId k A)
    IsAlgClosed.algebraMap_bijective_of_isIntegral
  let f : Coordinates k i →ₐ[k] k := e.symm.toAlgHom.comp (Ideal.Quotient.mkₐ k q.asIdeal)
  let t := fun j => f (X j)
  have hf : aeval t = f := by
    ext j
    exact aeval_X t j
  refine ⟨t, Ideal.ext fun a => ?_⟩
  change a ∈ q.asIdeal ↔ aeval t a = 0
  rw [hf, Ideal.Quotient.eq_zero_iff_mem.symm]
  exact (map_eq_zero_iff _ e.symm.injective).symm

private theorem ambientPoint_surjective [IsAlgClosed k] (y : closedPoints (ambient k n)) :
    ∃ p : Point k n, ∀ {d : ℕ} (H : PolynomialRing k n), H.IsHomogeneous d →
      (H ∈ y.1.asHomogeneousIdeal ↔ eval p.rep H = 0) := by
  have hcover := Proj.iSup_basicOpen_eq_top (grading k n) (fun i : Fin (n + 1) => X i)
    polynomialIrrelevant_le_span
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp (hcover.ge (Set.mem_univ y.1))
  let x : Proj.basicOpen (grading k n) (X i) := ⟨y.1, hi⟩
  obtain ⟨t, ht⟩ := maximalPolynomialEvaluation i (ambientChart i x)
    ((ambientChart_closed i x).mp y.2)
  let p := Specs.SchemeFoundations.ClassicalProjectiveSets.chartPoint i t
  have hp : p ∈ coordinateOpen i := ClassicalProjectiveSets.chartPoint_mem i t
  refine ⟨p, fun H hH => ?_⟩
  rw [← ambientChart_mem i x hH, ht, RingHom.mem_ker,
    ← ClassicalProjectiveSets.chartCoordinates_chartPoint t hp]
  exact eval_dehomogenize_zero i ⟨p, hp⟩ hH

private theorem ambientPoint_injective {p q : Point k n}
    (h : ∀ {d : ℕ} (H : PolynomialRing k n), H.IsHomogeneous d →
      (eval p.rep H = 0 ↔ eval q.rep H = 0)) : p = q := by
  obtain ⟨i, hi⟩ := ClassicalProjectiveSets.exists_mem_coordinateOpen p
  have hpi : p.rep i ≠ 0 := hi
  have hqi : q.rep i ≠ 0 := by
    intro hq
    apply hpi
    simpa using (h (X i) (isHomogeneous_X k i)).mpr (by simpa using hq)
  have ht : chartCoordinates i ⟨p, hi⟩ = chartCoordinates i ⟨q, hqi⟩ := by
    funext j
    let a := Specs.SchemeFoundations.ClassicalProjectiveSets.normalize i p j
    have hH : (X j.1 - C a * X i : PolynomialRing k n).IsHomogeneous 1 :=
      (isHomogeneous_X k j.1).sub (isHomogeneous_C_mul_X a i)
    have hp : eval p.rep (X j.1 - C a * X i) = 0 := by
      simp [a, Specs.SchemeFoundations.ClassicalProjectiveSets.normalize, div_mul_cancel₀ _ hpi]
    have hq := (h _ hH).mp hp
    simp only [map_sub, map_mul, eval_X, eval_C, sub_eq_zero] at hq
    exact (div_eq_iff hqi).mpr hq |>.symm
  exact (ClassicalProjectiveSets.chartPoint_chartCoordinates ⟨p, hi⟩).symm.trans
    ((congrArg (Specs.SchemeFoundations.ClassicalProjectiveSets.chartPoint i) ht).trans
      (ClassicalProjectiveSets.chartPoint_chartCoordinates ⟨q, hqi⟩))

private theorem homogeneousIdeal_le {I J : ProjectiveIdeal k n}
    (h : ∀ (d : ℕ) (H : PolynomialRing k n), H.IsHomogeneous d → H ∈ I → H ∈ J) :
    I ≤ J := by
  change I.toIdeal ≤ J.toIdeal
  obtain ⟨s, hs⟩ := (Ideal.IsHomogeneous.iff_exists _ _).mp I.isHomogeneous
  rw [hs, Ideal.span_le]
  rintro _ ⟨f, hf, rfl⟩
  obtain ⟨d, hd⟩ := f.property
  apply h d f hd
  change (f : PolynomialRing k n) ∈ I.toIdeal
  rw [hs]
  exact Ideal.subset_span ⟨f, hf, rfl⟩

theorem ambientComparison : AmbientComparison.{u} := by
  intro k _ _ n
  classical
  choose f hf using (ambientPoint_exists (k := k) (n := n))
  have hfJ (p : Point k n) (J : ProjectiveIdeal k n) :
      J ≤ (f p).1.asHomogeneousIdeal ↔ p ∈ zeroLocus J := by
    rw [ClassicalProjectiveSets.mem_zeroLocus_iff]
    constructor
    · exact fun h H d HH hH => (hf p H hH).mp (h HH)
    · intro h
      apply homogeneousIdeal_le
      intro d H hH HH
      exact (hf p H hH).mpr (h H d HH hH)
  have hinj : Function.Injective f := by
    intro p q h
    apply ambientPoint_injective
    intro d H hH
    rw [← hf p H hH, h, hf q H hH]
  have hsurj : Function.Surjective f := by
    intro y
    obtain ⟨p, hp⟩ := ambientPoint_surjective y
    refine ⟨p, Subtype.ext (ProjectiveSpectrum.ext (HomogeneousIdeal.ext' ?_))⟩
    intro d H hH
    exact (hf p H hH).trans (hp H hH).symm
  have hpre (J : ProjectiveIdeal k n) :
      f ⁻¹' (Subtype.val ⁻¹' ProjectiveSpectrum.zeroLocus (grading k n) (J : Set (PolynomialRing k n))) =
        zeroLocus J := Set.ext fun p => hfJ p J
  have hcont : Continuous f := by
    apply continuous_induced_rng.mpr
    apply continuous_iff_isClosed.mpr
    intro T hT
    change IsClosed (f ⁻¹' (Subtype.val ⁻¹' T))
    let J := ProjectiveSpectrum.vanishingIdeal (𝒜 := grading k n) T
    rw [show T = ProjectiveSpectrum.zeroLocus (grading k n) (J : Set (PolynomialRing k n)) by
      exact hT.closure_eq.symm.trans
        (ProjectiveSpectrum.zeroLocus_vanishingIdeal_eq_closure (grading k n) T).symm]
    rw [hpre]
    exact (ClassicalProjectiveSets.isClosed_iff _).mpr ⟨J, rfl⟩
  have hclosed : IsClosedMap f := by
    intro T hT
    obtain ⟨J, rfl⟩ := (ClassicalProjectiveSets.isClosed_iff T).mp hT
    change IsClosed (f '' (zeroLocus J))
    rw [← hpre J, Set.image_preimage_eq _ hsurj]
    exact (ProjectiveSpectrum.isClosed_zeroLocus _ _).preimage continuous_subtype_val
  let e := Equiv.ofBijective f ⟨hinj, hsurj⟩
  exact ⟨e.toHomeomorphOfContinuousClosed hcont hclosed, hf⟩

private theorem closedRangePoints {X Y : Scheme.{u}} (f : X ⟶ Y) [IsClosedImmersion f] :
    f '' closedPoints X = Set.range f ∩ closedPoints Y := by
  rw [← f.isClosedEmbedding.preimage_closedPoints, Set.image_preimage_eq_inter_range, Set.inter_comm]

private theorem ambientSupport {E : AmbientHomeomorphism k n}
    (hE : IsAmbientIdentification E) (J : ProjectiveIdeal k n) (p : Point k n) :
    (E p).1 ∈ Set.range (quotientMapValue J) ↔ p ∈ zeroLocus J := by
  rw [ProjHomogeneousQuotients.image]
  change J.toIdeal ≤ (E p).1.asHomogeneousIdeal.toIdeal ↔ _
  rw [ClassicalProjectiveSets.mem_zeroLocus_iff]
  constructor
  · exact fun h H d HH hH => (hE p H hH).mp (h HH)
  · intro h
    apply homogeneousIdeal_le
    intro d H hH HH
    exact (hE p H hH).mpr (h H d HH hH)

theorem reconstruction : Reconstruction.{u} := by
  intro k _ _ n E hE X i _ _
  let T : Closeds (ambient k n) := ⟨Set.range i, i.isClosedEmbedding.isClosed_range⟩
  let W : Closeds (Point k n) := ⟨(fun p => (E p).1) ⁻¹' (T : Set (ambient k n)),
    T.isClosed.preimage (continuous_subtype_val.comp E.continuous)⟩
  let J := vanishingIdeal (W : Set (Point k n))
  let j := quotientMapValue J
  have hj := subschemeProperties (W : Set (Point k n)) W.isClosed
  letI : IsClosedImmersion j := hj.2.1
  letI : AlgebraicGeometry.IsReduced (quotientProj J) := hj.2.2
  have hclosed : Set.range j ∩ closedPoints (ambient k n) =
      (T : Set (ambient k n)) ∩ closedPoints (ambient k n) := by
    ext x
    by_cases hx : x ∈ closedPoints (ambient k n)
    · obtain ⟨p, hp⟩ := E.surjective ⟨x, hx⟩
      have he := congrArg Subtype.val hp
      change (E p).1 = x at he
      subst x
      simpa only [Set.mem_inter_iff, hx, and_true] using
        (ambientSupport hE J p).trans (by rw [hj.1]; rfl)
    · simp [hx]
  have hdet := FiniteTypeClosedPoints.closure_locally_closed_points k (ambient k n)
    (ambientStructure k n) (ambientLocallyOfFiniteType k n)
  have hrange : Set.range j = (T : Set (ambient k n)) := by
    rw [← j.isClosedEmbedding.isClosed_range.closure_eq, ← T.isClosed.closure_eq,
      ← hdet _ j.isClosedEmbedding.isClosed_range.isLocallyClosed,
      ← hdet _ T.isClosed.isLocallyClosed, hclosed]
  obtain ⟨e, he, _⟩ := ReducedClosedSubschemes.reduced_closed_structure_unique T i
    (show Set.range i = (T : Set (ambient k n)) from rfl)
  obtain ⟨d, hd, _⟩ := ReducedClosedSubschemes.reduced_closed_structure_unique T j hrange
  refine ⟨W, fun p => ?_, e.trans d.symm, ?_, ?_⟩
  · rw [closedRangePoints]
    exact ⟨fun h => ⟨h, (E p).2⟩, And.left⟩
  · change (e.hom ≫ d.inv) ≫ j = i
    rw [Category.assoc, ← he, ← hd, Iso.inv_hom_id_assoc]
  · intro f hf
    apply Iso.ext
    change f.hom = e.hom ≫ d.inv
    apply (cancel_mono j).mp
    change f.hom ≫ j = i at hf
    change f.hom ≫ j = (e.hom ≫ d.inv) ≫ j
    rw [hf, Category.assoc, ← he, ← hd, Iso.inv_hom_id_assoc]

private theorem quotientPointHomeomorphism {E : AmbientHomeomorphism k n}
    (hE : IsAmbientIdentification E) (J : ProjectiveIdeal k n) :
    ∃ e : ClosedPointHomeomorphism J, ∀ p : Points J, quotientMapValue J (e p).1 = (E p.1).1 := by
  let f := quotientMapValue J
  letI : IsClosedImmersion f := ProjHomogeneousQuotients.closedImmersion J
  let g : closedPoints (quotientProj J) → closedPoints (ambient k n) :=
    fun x => ⟨f x.1, by
      change x.1 ∈ f ⁻¹' closedPoints (ambient k n)
      rw [f.isClosedEmbedding.preimage_closedPoints]
      exact x.2⟩
  have hg : Topology.IsEmbedding g :=
    (f.isClosedEmbedding.isEmbedding.comp Topology.IsEmbedding.subtypeVal).codRestrict _ _
  have hrange (p : Point k n) : p ∈ zeroLocus J ↔ E p ∈ Set.range g := by
    rw [← ambientSupport hE J p]
    constructor
    · rintro ⟨x, hx⟩
      have h : x ∈ f ⁻¹' closedPoints (ambient k n) := by
        change quotientMapValue J x ∈ closedPoints (ambient k n)
        rw [hx]
        exact (E p).2
      rw [f.isClosedEmbedding.preimage_closedPoints] at h
      exact ⟨⟨x, h⟩, Subtype.ext hx⟩
    · rintro ⟨x, hx⟩
      exact ⟨x.1, congrArg Subtype.val hx⟩
  let e := (E.subtype hrange).trans hg.toHomeomorph.symm
  refine ⟨e, fun p => ?_⟩
  exact congrArg (fun x : Set.range g => x.1.1)
    (hg.toHomeomorph.apply_symm_apply (E.subtype hrange p))

private def quotientStructure (J : ProjectiveIdeal k n) :
    quotientProj J ⟶ Spec (CommRingCat.of k) :=
  quotientMapValue J ≫ ambientStructure k n

private theorem quotientLocallyOfFiniteType (J : ProjectiveIdeal k n) :
    LocallyOfFiniteType (quotientStructure J) := by
  letI : LocallyOfFiniteType (ambientStructure k n) := ambientLocallyOfFiniteType k n
  letI : IsClosedImmersion (quotientMapValue J) := ProjHomogeneousQuotients.closedImmersion J
  unfold quotientStructure
  infer_instance

private theorem openComparison {J : ProjectiveIdeal k n} (e : ClosedPointHomeomorphism J) :
    ∃ o : (quotientProj J).Opens ≃o Opens (Points J), ∀ U, o U = classicalOpen e U := by
  obtain ⟨r, hr⟩ := FiniteTypeClosedPoints.closed_points_opens_order_iso k (quotientProj J)
    (quotientStructure J) (quotientLocallyOfFiniteType J)
  let c : C(Points J, closedPoints (quotientProj J)) := ⟨e, e.continuous⟩
  let d : C(closedPoints (quotientProj J), Points J) := ⟨e.symm, e.symm.continuous⟩
  let t : Opens (closedPoints (quotientProj J)) ≃o Opens (Points J) :=
    { toFun := Opens.comap c
      invFun := Opens.comap d
      left_inv := fun U => Opens.ext (Set.ext fun x => by
        change e (e.symm x) ∈ U ↔ _
        rw [e.apply_symm_apply]
        rfl)
      right_inv := fun U => Opens.ext (Set.ext fun p => by
        change e.symm (e p) ∈ U ↔ _
        rw [e.symm_apply_apply]
        rfl)
      map_rel_iff' := fun {U V} => ⟨fun h x hx => by
        obtain ⟨p, rfl⟩ := e.surjective x
        exact h (x := p) hx, fun h _ hp => h hp⟩ }
  refine ⟨r.trans t, fun U => ?_⟩
  change Opens.comap c (r U) = _
  rw [hr]
  rfl

variable {J : ProjectiveIdeal k n} {E : AmbientHomeomorphism k n}
variable (hE : IsAmbientIdentification E) {e : ClosedPointHomeomorphism J}
variable (he : ∀ p : Points J, quotientMapValue J (e p).1 = (E p.1).1)

include hE he in
private theorem quotientPoint_mem (p : Points J) {d : ℕ} {H : PolynomialRing k n}
    (hH : H.IsHomogeneous d) :
    quotientHom J H ∈ (e p).1.asHomogeneousIdeal ↔ eval p.1.rep H = 0 := by
  have hh := hE p.1 H hH
  rw [← he p] at hh
  exact hh

private def quotientEvaluation (p : Points J) : (PolynomialRing k n ⧸ J.toIdeal) →+* k :=
  Ideal.Quotient.lift J.toIdeal (eval p.1.rep) (fun _ ha => p.2 ha)

private theorem quotientEvaluation_apply (p : Points J) (H : PolynomialRing k n) :
    quotientEvaluation p (quotientHom J H) = eval p.1.rep H := rfl

private theorem liftedHomogeneous {d : ℕ} (a : quotientPiece J d) :
    ∃ (H : PolynomialRing k n), H.IsHomogeneous d ∧ quotientHom J H = a.1 := by
  obtain ⟨H, hH, hq⟩ := a.2
  exact ⟨H, hH, hq⟩


include hE he in
private theorem quotientEvaluation_nonzero (p : Points J) {d : ℕ} (a : quotientPiece J d)
    (ha : a.1 ∉ (e p).1.asHomogeneousIdeal) : quotientEvaluation p a.1 ≠ 0 := by
  obtain ⟨H, hH, hq⟩ := liftedHomogeneous a
  rw [← hq, quotientEvaluation_apply]
  exact fun h => ha (hq ▸ (quotientPoint_mem hE he p hH).mpr h)

private abbrev closedProjectivePoint (p : Points J) : ProjectiveSpectrum (quotientPiece J) := (e p).1

include hE he in
/-- A common localization multiplier can be replaced by a homogeneous component
outside the prime when the two cross products are homogeneous of the same degree. -/
private theorem evaluate_cross_products (p : Points J)
    (a b : NumDenSameDeg (quotientPiece J)
      (closedProjectivePoint (e := e) p).asHomogeneousIdeal.toIdeal.primeCompl)
    (h : Localization.mk a.num.1 ⟨a.den.1, a.den_mem⟩ =
      Localization.mk b.num.1 ⟨b.den.1, b.den_mem⟩) :
    quotientEvaluation p a.num.1 / quotientEvaluation p a.den.1 =
      quotientEvaluation p b.num.1 / quotientEvaluation p b.den.1 := by
  have hr := Localization.mk_eq_mk_iff.mp h
  rw [Localization.r_eq_r'] at hr
  obtain ⟨c, hc⟩ := hr
  have hcomp : ∃ d, (DirectSum.decompose (quotientPiece J) c.1 d).1 ∉
      (e p).1.asHomogeneousIdeal := by
    by_contra! hh
    exact c.property ((e p).1.asHomogeneousIdeal.isHomogeneous.mem_iff.mpr hh)
  obtain ⟨d, hd⟩ := hcomp
  have hab : b.den.1 * a.num.1 ∈ quotientPiece J (b.deg + a.deg) :=
    SetLike.mul_mem_graded b.den.2 a.num.2
  have hba : a.den.1 * b.num.1 ∈ quotientPiece J (b.deg + a.deg) := by
    simpa only [add_comm a.deg b.deg] using (SetLike.mul_mem_graded a.den.2 b.num.2 :
      a.den.1 * b.num.1 ∈ quotientPiece J (a.deg + b.deg))
  change c.1 * (b.den.1 * a.num.1) = c.1 * (a.den.1 * b.num.1) at hc
  have h := congrArg (fun x => (DirectSum.decompose (quotientPiece J) x
    (d + (b.deg + a.deg))).1) hc
  rw [DirectSum.coe_decompose_mul_add_of_right_mem _ hab,
    DirectSum.coe_decompose_mul_add_of_right_mem _ hba] at h
  have h := congrArg (quotientEvaluation p) h
  simp only [map_mul] at h
  have hc' := quotientEvaluation_nonzero hE he p _ hd
  have ha' := quotientEvaluation_nonzero hE he p a.den a.den_mem
  have hb' := quotientEvaluation_nonzero hE he p b.den b.den_mem
  apply (div_eq_div_iff ha' hb').mpr
  simpa only [mul_comm (quotientEvaluation p b.den.1) (quotientEvaluation p a.num.1),
    mul_comm (quotientEvaluation p a.den.1) (quotientEvaluation p b.num.1)] using
    (mul_left_cancel₀ hc' h)

include hE he in
private def localEvaluation (p : Points J) : LocalRingAt (e p).1 →+* k where
  toFun x := Quotient.liftOn' x (fun a => quotientEvaluation p a.num.1 /
    quotientEvaluation p a.den.1) (evaluate_cross_products hE he p)
  map_one' := by
    change quotientEvaluation p 1 / quotientEvaluation p 1 = 1
    simp
  map_zero' := by
    change quotientEvaluation p 0 / quotientEvaluation p 1 = 0
    simp
  map_mul' x y := by
    obtain ⟨a, rfl⟩ := HomogeneousLocalization.mk_surjective x
    obtain ⟨b, rfl⟩ := HomogeneousLocalization.mk_surjective y
    rw [← HomogeneousLocalization.mk_mul]
    change quotientEvaluation p (a.num.1 * b.num.1) /
        quotientEvaluation p (a.den.1 * b.den.1) = _
    simp only [map_mul]
    exact (div_mul_div_comm _ _ _ _).symm
  map_add' x y := by
    obtain ⟨a, rfl⟩ := HomogeneousLocalization.mk_surjective x
    obtain ⟨b, rfl⟩ := HomogeneousLocalization.mk_surjective y
    rw [← HomogeneousLocalization.mk_add]
    change quotientEvaluation p (a.den.1 * b.num.1 + b.den.1 * a.num.1) /
        quotientEvaluation p (a.den.1 * b.den.1) = _
    simp only [map_mul, map_add]
    rw [add_comm, mul_comm (quotientEvaluation p b.den.1)]
    exact (div_add_div (quotientEvaluation p a.num.1) (quotientEvaluation p b.num.1)
      (quotientEvaluation_nonzero hE he p a.den a.den_mem)
      (quotientEvaluation_nonzero hE he p b.den b.den_mem)).symm

include hE he in
private theorem localEvaluation_fraction (p : Points J)
    {d : ℕ} {a b : PolynomialRing k n} (ha : a.IsHomogeneous d) (hb : b.IsHomogeneous d)
    (hn : quotientHom J b ∉ (e p).1.asHomogeneousIdeal) :
    localEvaluation hE he p (fractionAt (e p).1 ha hb hn) =
      eval p.1.rep a / eval p.1.rep b := rfl

include hE he in
private theorem isRegular_sectionValue (U : (quotientProj J).Opens) (s : Γ(quotientProj J, U)) :
    IsRegular (classicalOpen e U)
      (fun p => localEvaluation hE he p.1 (sectionAt s ⟨(e p.1).1, p.2⟩)) := by
  intro p
  obtain ⟨V, hp, hVU, d, a, b, hden, hfrac⟩ := s.property ⟨(e p.1).1, p.2⟩
  obtain ⟨A, hA, hqa⟩ := liftedHomogeneous a
  obtain ⟨B, hB, hqb⟩ := liftedHomogeneous b
  have ea : (⟨quotientHom J A, (quotientHom J).map_mem hA⟩ : quotientPiece J d) = a :=
    Subtype.ext hqa
  have eb : (⟨quotientHom J B, (quotientHom J).map_mem hB⟩ : quotientPiece J d) = b :=
    Subtype.ext hqb
  subst a
  subst b
  refine ⟨classicalOpen e V, fun _ hx => leOfHom hVU hx, hp, d, A, B, hA, hB, fun q => ?_⟩
  have hn : quotientHom J B ∉ (e q.1).1.asHomogeneousIdeal := hden ⟨(e q.1).1, q.2⟩
  refine ⟨fun h => hn ((quotientPoint_mem hE he q.1 hB).mpr h), ?_⟩
  have hh : sectionAt s ⟨(e q.1).1, leOfHom hVU q.2⟩ = fractionAt (e q.1).1 hA hB hn :=
    hfrac ⟨(e q.1).1, q.2⟩
  change localEvaluation hE he q.1 (sectionAt s ⟨(e q.1).1, leOfHom hVU q.2⟩) = _
  rw [hh, localEvaluation_fraction]

private def regularEvaluation (U : (quotientProj J).Opens) :
    Γ(quotientProj J, U) →+* regularFunctions (classicalOpen e U) where
  toFun s := ⟨fun p => localEvaluation hE he p.1 (sectionAt s ⟨(e p.1).1, p.2⟩),
    isRegular_sectionValue hE he U s⟩
  map_one' := Subtype.ext (funext fun p => map_one (localEvaluation hE he p.1))
  map_mul' _ _ := Subtype.ext (funext fun p => map_mul (localEvaluation hE he p.1) _ _)
  map_zero' := Subtype.ext (funext fun p => map_zero (localEvaluation hE he p.1))
  map_add' _ _ := Subtype.ext (funext fun p => map_add (localEvaluation hE he p.1) _ _)

private theorem regularEvaluation_injective [AlgebraicGeometry.IsReduced (quotientProj J)]
    (o : (quotientProj J).Opens ≃o Opens (Points J))
    (ho : ∀ U, o U = classicalOpen e U) (U : (quotientProj J).Opens) :
    Function.Injective (regularEvaluation hE he U) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro s hs
  apply eq_zero_of_basicOpen_eq_bot s
  apply o.injective
  rw [o.map_bot, ho]
  apply bot_unique
  intro p hp
  have hpU : (e p).1 ∈ U := (quotientProj J).basicOpen_le s hp
  let q : classicalOpen e U := ⟨p, hpU⟩
  have heval : localEvaluation hE he p (sectionAt s ⟨(e p).1, hpU⟩) = 0 :=
    congrArg (fun t : regularFunctions (classicalOpen e U) => t.val q) hs
  have hu := ((quotientProj J).mem_basicOpen s (e p).1 hpU).mp hp
  have hg := hu.map (Proj.stalkIso' (quotientPiece J) (e p).1)
  have hstalk : Proj.stalkIso' (quotientPiece J) (e p).1
      ((quotientProj J).presheaf.germ U (e p).1 hpU s) = sectionAt s ⟨(e p).1, hpU⟩ :=
    Proj.stalkIso'_germ (quotientPiece J) U (e p).1 hpU s
  have hg' : IsUnit (sectionAt s ⟨(e p).1, hpU⟩) := hstalk ▸ hg
  have hv := hg'.map (localEvaluation hE he p)
  rw [heval] at hv
  exact (not_isUnit_zero hv).elim

private def fractionSection (V : (quotientProj J).Opens) {d : ℕ} {a b : PolynomialRing k n}
    (ha : a.IsHomogeneous d) (hb : b.IsHomogeneous d)
    (hn : ∀ x : V, quotientHom J b ∉ (x : quotientProj J).asHomogeneousIdeal) :
    Γ(quotientProj J, V) :=
  ⟨fun x => fractionAt x.val ha hb (hn x), fun x =>
    ⟨V, x.2, 𝟙 _, d,
      ⟨quotientHom J a, (quotientHom J).map_mem ha⟩,
      ⟨quotientHom J b, (quotientHom J).map_mem hb⟩, hn, fun _ => rfl⟩⟩

private theorem regularEvaluation_surjective [AlgebraicGeometry.IsReduced (quotientProj J)]
    (o : (quotientProj J).Opens ≃o Opens (Points J))
    (ho : ∀ U, o U = classicalOpen e U) (U : (quotientProj J).Opens) :
    Function.Surjective (regularEvaluation hE he U) := by
  classical
  intro t
  choose W hWU hxW d a b ha hb hw using t.property
  let V (x : classicalOpen e U) := o.symm (W x)
  have hV (x : classicalOpen e U) : classicalOpen e (V x) = W x := by
    rw [← ho, o.apply_symm_apply]
  have hVU (x : classicalOpen e U) : V x ≤ U := by
    apply o.le_iff_le.mp
    rw [ho, hV, ho]
    exact hWU x
  have hxV (x : classicalOpen e U) : (e x.1).1 ∈ V x := by
    change x.1 ∈ classicalOpen e (V x)
    rw [hV]
    exact hxW x
  have hcover : iSup V = U := by
    apply le_antisymm (iSup_le hVU)
    apply o.le_iff_le.mp
    rw [ho, ho]
    intro p hp
    exact Opens.mem_iSup.mpr ⟨⟨p, hp⟩, hxV ⟨p, hp⟩⟩
  have hden (x : classicalOpen e U) :
      V x ≤ Proj.basicOpen (quotientPiece J) (quotientHom J (b x)) := by
    apply o.le_iff_le.mp
    rw [ho, hV, ho]
    intro p hp
    change quotientHom J (b x) ∉ (e p).1.asHomogeneousIdeal
    exact fun h => (hw x ⟨p, hp⟩).1 ((quotientPoint_mem hE he p (hb x)).mp h)
  let s (x : classicalOpen e U) :=
    fractionSection (V x) (ha x) (hb x) (fun y => hden x y.2)
  have hs (x : classicalOpen e U) {p : Points J} (hp : (e p).1 ∈ V x) :
      localEvaluation hE he p (sectionAt (s x) ⟨(e p).1, hp⟩) =
        t.val ⟨p, hVU x hp⟩ := by
    change localEvaluation hE he p
      (fractionAt (e p).1 (ha x) (hb x) (hden x hp)) = _
    have hp' : p ∈ W x := hV x ▸ (show p ∈ classicalOpen e (V x) from hp)
    exact (localEvaluation_fraction hE he p (ha x) (hb x) (hden x hp)).trans
      (hw x ⟨p, hp'⟩).2.symm
  let F := (quotientProj J).presheaf
  have hcompat : TopCat.Presheaf.IsCompatible F V s := by
    intro x y
    apply regularEvaluation_injective hE he o ho (V x ⊓ V y)
    apply Subtype.ext
    funext p
    change localEvaluation hE he p.1 (sectionAt (s x) ⟨(e p.1).1, p.2.1⟩) =
      localEvaluation hE he p.1 (sectionAt (s y) ⟨(e p.1).1, p.2.2⟩)
    rw [hs, hs]
  obtain ⟨g, hg, _⟩ := (ProjectiveSpectrum.Proj.structureSheaf (quotientPiece J)).existsUnique_gluing'
    V U (fun x => homOfLE (hVU x)) hcover.ge s hcompat
  refine ⟨g, Subtype.ext (funext fun p => ?_)⟩
  have hh := congrArg (fun r : Γ(quotientProj J, V p) =>
    sectionAt r ⟨(e p.1).1, hxV p⟩) (hg p)
  change sectionAt g ⟨(e p.1).1, p.2⟩ = sectionAt (s p) ⟨(e p.1).1, hxV p⟩ at hh
  change localEvaluation hE he p.1 (sectionAt g ⟨(e p.1).1, p.2⟩) = t.val p
  rw [hh, hs]

include hE he in
private theorem sheafComparison [AlgebraicGeometry.IsReduced (quotientProj J)] :
    Nonempty (SheafComparison J e) := by
  obtain ⟨o, ho⟩ := openComparison e
  let r (U : (quotientProj J).Opens) := RingEquiv.ofBijective (regularEvaluation hE he U)
    ⟨regularEvaluation_injective hE he o ho U, regularEvaluation_surjective hE he o ho U⟩
  refine ⟨⟨o, ho, r, ?_, ?_⟩⟩
  · intro U V h s
    rfl
  · intro U s p d a b ha hb hn hfrac
    refine ⟨fun hbzero => hn ((quotientPoint_mem hE he p.1 hb).mpr hbzero), ?_⟩
    change localEvaluation hE he p.1 (sectionAt s ⟨(e p.1).1, p.2⟩) = _
    rw [hfrac, localEvaluation_fraction]

theorem classicalComparison : ClassicalComparison.{u} := by
  intro k _ _ n E hE W hW
  let J := vanishingIdeal W
  letI : AlgebraicGeometry.IsReduced (quotientProj J) := (subschemeProperties W hW).2.2
  obtain ⟨e, he⟩ := quotientPointHomeomorphism hE J
  exact ⟨e, he, sheafComparison hE he⟩

end

end SchemeFoundations.ClassicalProjectiveComparison
