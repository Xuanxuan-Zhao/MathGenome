import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_D02_05
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D02_05_Clear
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D02_05_Lines
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D02_04
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_FieldLinear
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D02_05_SupportData
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D02_05_LocalJetCodes
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D02_05_FormCoordinates

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open scoped AlgebraicGeometry

set_option linter.style.haveILetI false

namespace JointGeometry.PlaneCurveRiemannRoch

noncomputable section

open Specs.JointGeometry.PlaneCurve
open Specs.JointGeometry.PlaneCurveClear
open Specs.JointGeometry.PlaneCurveRiemannRoch
open private sectionOrder_eq order_coheight from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D02_05_Clear

set_option maxHeartbeats 800000 in
theorem jet_order : JetOrder := by
  intro C hIntegral hC hI M m P i hi s n
  classical
  letI : Smooth (structureMap C) := hC
  letI := LocallyOfFiniteType.isLocallyNoetherian (structureMap C)
  obtain ⟨_, hdvr⟩ := JointGeometry.PlaneCurveCharts.closedPointDVR C hC hI P
  letI : IsDiscreteValuationRing (localRing C P) := hdvr
  letI : Nonempty (modelOpen C M i) := ⟨⟨P.val, hi⟩⟩
  let R := localRing C P
  let K := functionField C
  let g : R := (scheme C).presheaf.germ _ P.val hi (globalCoefficient C M m i s)
  let f : K := genericCoefficient C M m i s
  have hg : algebraMap R K g = f :=
    (scheme C).algebraMap_germ_eq_germToFunctionField hi _
  change Ideal.Quotient.mk _ g = 0 ↔ _
  rw [Ideal.Quotient.eq_zero_iff_mem, sectionOrder_eq]
  change g ∈ _ ↔ _ ≤ if f = 0 then ⊤ else _
  by_cases hf : f = 0
  · have hzero : g = 0 := (IsFractionRing.injective R K) (by rw [hg, hf, map_zero])
    simp [hf, hzero]
  rw [ite_eq_right hf, WithTop.coe_le_coe]
  have hc := order_coheight C P
  letI : Ring.KrullDimLE 1 R := krullDimLE_of_coheight_le hc.le
  let v := IsDiscreteValuationRing.maximalIdeal R
  change g ∈ v.asIdeal ^ n ↔ (n : ℤ) ≤ Scheme.ord f P.val
  rw [← v.intValuation_le_pow_iff_mem, Scheme.le_ord_iff hc hf]
  change v.intValuation g ≤ WithZero.exp (-(n : ℤ)) ↔
    WithZero.exp (n : ℤ) ≤ Ring.ordFrac R f
  rw [Ring.ordFrac_eq_valuation_inv, ← hg, v.valuation_of_algebraMap]
  have hv : v.intValuation g ≠ 0 :=
    v.intValuation_ne_zero g (fun hz => hf (by rw [← hg, hz, map_zero]))
  rw [le_inv_comm₀ (by exact WithZero.zero_lt_coe _) (zero_lt_iff.mpr hv), ← WithZero.exp_neg]

theorem finite_jet_conditions : FiniteJetConditions := by
  intro C hIntegral hC hI M m B hB s
  classical
  constructor
  · intro h P hP i hi
    apply (jet_order C hC hI M m P i hi s _).mpr
    rw [Int.toNat_of_nonneg (hB P)]
    exact h P i hi
  · intro h P i hi
    by_cases hP : P ∈ B.support
    · simpa only [Int.toNat_of_nonneg (hB P)] using
        (jet_order C hC hI M m P i hi s _).mp (h P hP i hi)
    · rw [Finsupp.notMem_support_iff.mp hP]
      apply (jet_order C hC hI M m P i hi s 0).mp
      rw [jet, localJet, Ideal.Quotient.eq_zero_iff_mem, pow_zero, Ideal.one_eq_top]
      exact Submodule.mem_top


open Specs.JointGeometry.PlaneCurveSections (Sections)
open Specs.SchemeFoundations.PlaneHypersurfaceTwistSequence (Equation)
open private chartValue_eq from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D02_04
open private germ_restrict globalCoefficient_frame from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D02_05_Clear

attribute [local instance] MvPolynomial.gradedAlgebra

private theorem genericCoefficient_form (C : Data ℚ) [IsIntegral (scheme C)]
    (M : Comparison) (m : ℕ) (p : MvPolynomial (Fin 3) ℚ) (s : Γ(twist C M m, ⊤))
    (hp : RepresentsForm C M m p s) (i : Fin 3) [Nonempty (standardOpen C i)]
    [Nonempty (modelOpen C M i)] :
    genericCoefficient C M m i s = formValue C i p := by
  unfold genericCoefficient formValue
  rw [← hp i]
  exact germ_restrict (modelOpen_eq C M i).le _

set_option maxHeartbeats 1200000 in
theorem ratio_basis_exists : RatioBasisExists := by
  intro C hd hC hI input D hD
  classical
  letI : GeometricallyIntegral (structureMap C) := hI
  letI : IsIntegral (scheme C) := GeometricallyIntegral.isIntegral_of_subsingleton (structureMap C)
  letI : Module ℚ (functionField C) := Module.compHom _ (fieldScalars C)
  obtain ⟨M⟩ := JointGeometry.PlaneCurve.comparison_exists ℚ
  obtain ⟨a, m, h, s, H, ha, hm, hp, h0, hh, hs, hn, hH, hdom⟩ :=
    JointGeometry.PlaneCurveClear.denominator_exists C hd hC hI input D hD M
  letI : Module ℚ Γ(twist C M (m : ℤ), ⊤) := Module.compHom _ (baseScalars C)
  obtain ⟨L, V, e, hL, hV, he, hr⟩ :=
    JointGeometry.PlaneCurveClear.clearing_equivalence C hC hI D M m s H hH hdom hn
  obtain ⟨r, hrChart, hrSurj, _⟩ :=
    JointGeometry.PlaneCurveSections.restriction C hC hI M m
  letI : Module.Finite ℚ (Equation ℚ m) :=
    Module.Finite.of_fg (MvPolynomial.homogeneousSubmodule_fg ℚ (σ := Fin 3) m)
  letI : Module.Finite ℚ (Sections C M m) := Module.Finite.of_surjective r hrSurj
  letI : Module.Finite ℚ Γ(twist C M (m : ℤ), ⊤) :=
    inferInstanceAs (Module.Finite ℚ (Sections C M m))
  letI : Module.Finite ℚ V := inferInstance
  letI : Module.Finite ℚ L := Module.Finite.of_surjective e.symm.toLinearMap e.symm.surjective
  let b := Module.finBasis ℚ L
  choose p hp' using fun j => hrSurj (e (b j)).val
  have hrepr (j : Fin (Module.finrank ℚ L)) :
      RepresentsForm C M m (p j).val (e (b j)).val := by
    intro i
    rw [← chartValue_eq C M (p j) i (modelOpen_eq C M i)]
    apply (JointGeometry.PlaneCurve.chartFrame_bijective C M m i).injective
    change _ • chartFrame C M (m : ℤ) i =
      globalCoefficient C M m i (e (b j)).val • chartFrame C M (m : ℤ) i
    rw [globalCoefficient_frame, ← hrChart, hp']
    rfl
  refine ⟨m, Module.finrank ℚ L, ⟨h, hh⟩, p, ?_, ?_⟩
  · intro he
    exact (h0.resolve_right (by simp [he])).symm
  · intro i hi
    letI : Nonempty (modelOpen C M i) := (modelOpen_eq C M i).symm ▸ hi
    have hdval := genericCoefficient_form C M m h s hs i
    change formValue C i h ≠ 0 ∧ _
    refine ⟨hdval ▸ hn i, ?_⟩
    have heq : (fun j => formValue C i (p j).val / formValue C i h) =
        fun j => (b j).val := by
      funext j
      rw [← hdval, ← genericCoefficient_form C M m _ _ (hrepr j) i, ← hr]
      simp
    change LinearIndependent ℚ (fun j => formValue C i (p j).val / formValue C i h) ∧
      (Submodule.span ℚ (Set.range fun j => formValue C i (p j).val / formValue C i h) :
        Set (functionField C)) = riemannRoch C hC D
    rw [heq]
    refine ⟨b.linearIndependent.map' L.subtype (LinearMap.ker_eq_bot.mpr Subtype.val_injective), ?_⟩
    rw [← hL]
    suffices Submodule.span ℚ (Set.range fun j => (b j).val) = L by rw [this]
    change Submodule.span ℚ (Set.range (L.subtype ∘ b)) = L
    rw [Set.range_comp, ← Submodule.map_span, b.span_eq, Submodule.map_top,
      Submodule.range_subtype]


open private chart_cover order_mul from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D02_05_Clear

open JointGeometry.GEO02.FieldLinear
open JointGeometry.GEO02.IncrementalLinear (vectorValue)

theorem kernel_transport : KernelTransport := by
  intro E d n A W _ _ V e
  obtain ⟨_, _, _, hLI, hspan, _⟩ := analyze_correct A
  let r := vectorValue ∘ (analyze A).relations
  have hr (j : Fin (analyze A).nullity) : r j ∈ LinearMap.ker (matrix A).mulVecLin :=
    hspan ▸ Submodule.subset_span (Set.mem_range_self j)
  let b (j : Fin (analyze A).nullity) : LinearMap.ker (matrix A).mulVecLin :=
    ⟨r j, hr j⟩
  let f := V.subtype.comp e.toLinearMap
  have hb : LinearIndependent ℚ b :=
    LinearIndependent.of_comp (LinearMap.ker (matrix A).mulVecLin).subtype hLI
  refine ⟨b, fun _ => rfl, hb.map' f (LinearMap.ker_eq_bot.mpr
    (Subtype.val_injective.comp e.injective)), ?_⟩
  have htop : Submodule.span ℚ (Set.range b) = ⊤ :=
    (Submodule.span_range_subtype_eq_top_iff _ hr).mpr hspan
  change Submodule.span ℚ (Set.range (f ∘ b)) = V
  rw [Set.range_comp, ← Submodule.map_span, htop, Submodule.map_top]
  rw [LinearMap.range_comp, LinearMap.range_eq_top.mpr e.surjective, Submodule.map_subtype_top]

set_option maxHeartbeats 800000 in
theorem quotient_coordinates_correct : QuotientCoordinatesCorrect := by
  intro K _ E d n B
  classical
  let A : CodedMatrix E n d := fun i => Vector.ofFn (fun j => (B j).get i)
  let a := rowAnalysis B
  let N := matrix (quotientCoordinates B)
  change LinearMap.ker N.mulVecLin = LinearMap.range (matrix B).mulVecLin ∧
    Function.Surjective N.mulVecLin ∧
    ∀ j, N.mulVecLin (Pi.single (a.rejected j) 1) = Pi.single j 1
  obtain ⟨hRank, _, _, _, hSpan, hId⟩ := analyze_correct A
  have ht : matrix A = (matrix B).transpose := by
    ext i j
    simp [A, matrix, vectorValue]
    rfl
  have hn (j : Fin a.nullity) (i : Fin d) : N j i = vectorValue (a.relations j) i := by
    simp [N, matrix, quotientCoordinates, vectorValue, a]
    rfl
  have hunit (j : Fin a.nullity) :
      N.mulVecLin (Pi.single (a.rejected j) 1) = Pi.single j 1 := by
    rw [Matrix.mulVecLin_apply, Matrix.mulVec_single_one]
    funext i
    rw [Matrix.col_apply, hn]
    exact (hId i j).trans (by rw [Pi.single_apply, eq_comm]; rfl)
  have hsurj : Function.Surjective N.mulVecLin := by
    rw [← LinearMap.range_eq_top, eq_top_iff, ← (Pi.basisFun K (Fin a.nullity)).span_eq,
      Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    exact ⟨Pi.single (a.rejected j) 1, by simpa using hunit j⟩
  refine ⟨?_, hsurj, hunit⟩
  symm
  apply Submodule.eq_of_le_of_finrank_le
  · have hzero : N * matrix B = 0 := by
      ext i j
      have hmem : vectorValue (a.relations i) ∈ LinearMap.ker (matrix A).mulVecLin :=
        hSpan ▸ Submodule.subset_span (Set.mem_range_self i)
      have hj := congrFun (LinearMap.mem_ker.mp hmem) j
      simpa only [Matrix.mul_apply, Matrix.zero_apply, Matrix.mulVecLin_apply, Matrix.mulVec,
        dotProduct, ht, Matrix.transpose_apply, hn, Pi.zero_apply, mul_comm] using hj
    rw [LinearMap.range_le_ker_iff, ← Matrix.mulVecLin_mul, hzero]
    simp
  · have hpart := Fintype.card_congr a.partition
    simp only [Fintype.card_fin, Fintype.card_sum] at hpart
    have hdim := N.mulVecLin.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_fin_fun,
      Module.finrank_fin_fun] at hdim
    change Module.finrank K (LinearMap.ker N.mulVecLin) ≤ (matrix B).rank
    rw [ht, Matrix.rank_transpose] at hRank
    change a.rank = (matrix B).rank at hRank
    change a.nullity + Module.finrank K (LinearMap.ker N.mulVecLin) = d at hdim
    omega


theorem section_coordinates : SectionCoordinates := by
  intro K _ E d n B V _ _ r hr hk
  let N := (matrix (quotientCoordinates B)).mulVecLin
  obtain ⟨hN, hsurj, hunit⟩ := quotient_coordinates_correct B
  change ∀ j, N (Pi.single ((rowAnalysis B).rejected j) 1) = Pi.single j 1 at hunit
  have heq : N.ker = r.ker := hN.trans hk.symm
  let e := (N.quotKerEquivOfSurjective hsurj).symm.trans
    ((Submodule.quotEquivOfEq _ _ heq).trans (r.quotKerEquivOfSurjective hr))
  refine ⟨e, fun x => ?_⟩
  have hNx : N (liftCoordinates B x) = x := by
    simp only [liftCoordinates, map_sum, map_smul, hunit]
    funext i
    simp [Finset.sum_apply, Pi.single_apply, Pi.smul_apply, mul_ite]
  change r.quotKerEquivOfSurjective hr
      ((Submodule.quotEquivOfEq _ _ heq) ((N.quotKerEquivOfSurjective hsurj).symm x)) =
    r (liftCoordinates B x)
  conv_lhs => rw [← hNx, LinearMap.quotKerEquivOfSurjective_symm_apply,
    Submodule.quotEquivOfEq_mk, LinearMap.quotKerEquivOfSurjective_apply_mk]

theorem solution_basis : SolutionBasis := by
  intro E d n A W U _ _ _ _ V L g e h
  let P := LinearMap.ker (matrix A).mulVecLin
  let g' : P →ₗ[ℚ] V := (g.toLinearMap.comp P.subtype).codRestrict V
    (fun x => (h x.val).mp x.property)
  have hg : Function.Bijective g' := by
    refine ⟨fun x y hx => Subtype.ext (g.injective (congrArg Subtype.val hx)), ?_⟩
    intro y
    refine ⟨⟨g.symm y.val, (h _).mpr (by simp [y.property])⟩, Subtype.ext ?_⟩
    exact g.apply_symm_apply y.val
  let gEq := LinearEquiv.ofBijective g' hg
  obtain ⟨b, hb, hi, hs⟩ := kernel_transport A L (gEq.trans e)
  exact ⟨g' ∘ b, fun j => congrArg g (hb j), hi, hs⟩

theorem jet_power_basis : JetPowerBasis := by
  intro g hI hg N p
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, Polynomial.X_pow_dvd_iff]
  constructor
  · intro h j k
    rw [h _ j.isLt, map_zero, Polynomial.coeff_zero]
  · intro h j hj
    apply (AdjoinRoot.powerBasisAux' hg).repr.injective
    ext k
    simpa only [AdjoinRoot.powerBasisAux'_repr_apply_to_fun, map_zero, Finsupp.zero_apply]
      using h ⟨j, hj⟩ k


open private ratio_chart_independent from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D02_05_Clear

private theorem section_order_in_charts (C : Data ℚ) [IsIntegral (scheme C)] (hC : IsSmooth C)
    (M : Comparison) (m : ℤ) (s t : Γ(twist C M m, ⊤)) (H : Divisor C)
    (hH : HasZeroDivisor C hC M m s H)
    (hn : ∀ i [Nonempty (modelOpen C M i)], genericCoefficient C M m i s ≠ 0)
    (P : ClosedPoint C) (i j : Fin 3) (hi : P.val ∈ modelOpen C M i)
    (hj : P.val ∈ modelOpen C M j) :
    sectionOrder C hC M m P i hi t = sectionOrder C hC M m P j hj t := by
  classical
  letI : Nonempty (modelOpen C M i) := ⟨⟨P.val, hi⟩⟩
  letI : Nonempty (modelOpen C M j) := ⟨⟨P.val, hj⟩⟩
  let q := genericCoefficient C M m i t / genericCoefficient C M m i s
  have hq := ratio_chart_independent C M m i j s t (hn i) (hn j)
  have hti : genericCoefficient C M m i t = q * genericCoefficient C M m i s :=
    ((eq_div_iff (hn i)).mp rfl).symm
  have htj : genericCoefficient C M m j t = q * genericCoefficient C M m j s :=
    ((eq_div_iff (hn j)).mp hq).symm
  have hh₁ := hH P i hi
  have hh₂ := hH P j hj
  rw [sectionOrder_eq, ite_eq_right (hn i), WithTop.coe_inj] at hh₁
  rw [sectionOrder_eq, ite_eq_right (hn j), WithTop.coe_inj] at hh₂
  rw [sectionOrder_eq, sectionOrder_eq, hti, htj]
  by_cases hq0 : q = 0
  · simp [hq0]
  · rw [ite_eq_right (mul_ne_zero hq0 (hn i)), ite_eq_right (mul_ne_zero hq0 (hn j)),
      order_mul C hC P hq0 (hn i), order_mul C hC P hq0 (hn j), hh₁, hh₂]

set_option maxHeartbeats 1200000 in
theorem ratio_basis_from_jets : RatioBasisFromJets := by
  intro C hC hI M m D H h s
  letI : GeometricallyIntegral (structureMap C) := hI
  letI : IsIntegral (scheme C) := GeometricallyIntegral.isIntegral_of_subsingleton (structureMap C)
  letI : Module ℚ (functionField C) := Module.compHom _ (fieldScalars C)
  letI : Module ℚ Γ(twist C M (m : ℤ), ⊤) := Module.compHom _ (baseScalars C)
  intro E d n A g p hh hH hdom hn hp hA
  obtain ⟨L, V, e, hL, hV, _, hr⟩ :=
    JointGeometry.PlaneCurveClear.clearing_equivalence C hC hI D M m s H hH hdom hn
  have hB (P : ClosedPoint C) : 0 ≤ (H - D) P :=
    sub_nonneg.mpr ((le_max_right 0 (D P)).trans (hdom P))
  have hchar (x : Fin n → ℚ) : (matrix A).mulVecLin x = 0 ↔ g x ∈ V := by
    rw [hA]
    change _ ↔ g x ∈ (V : Set Γ(twist C M (m : ℤ), ⊤))
    rw [hV]
    change _ ↔ ∀ (P : ClosedPoint C) (i : Fin 3) (hi : P.val ∈ modelOpen C M i),
      (↑((H - D) P) : WithTop ℤ) ≤ sectionOrder C hC M m P i hi (g x)
    rw [finite_jet_conditions C hC hI M m (H - D) hB (g x)]
    constructor
    · intro h P hP j hj
      obtain ⟨i, hi, hzero⟩ := h P hP
      apply (jet_order C hC hI M m P j hj (g x) _).mpr
      rw [← section_order_in_charts C hC M m s (g x) H hH hn P i j hi hj]
      exact (jet_order C hC hI M m P i hi (g x) _).mp hzero
    · intro h P hP
      obtain ⟨i, hi⟩ := Opens.mem_iSup.mp ((chart_cover C M).symm ▸
        (show P.val ∈ (⊤ : (scheme C).Opens) from trivial))
      exact ⟨i, hi, h P hP i hi⟩
  obtain ⟨b, hb, hi, hspan⟩ := solution_basis A V L g e.symm hchar
  intro i hiU
  letI : Nonempty (modelOpen C M i) := (modelOpen_eq C M i).symm ▸ hiU
  have hd := genericCoefficient_form C M m h.val s hh i
  have hratio (j : Fin (analyze A).nullity) :
      formValue C i (p (vectorValue ((analyze A).relations j))).val / formValue C i h.val =
        (e.symm (b j)).val := by
    rw [hr (b j) i, hb j]
    exact (congrArg₂ (· / ·)
      (genericCoefficient_form C M m _ _ (hp (vectorValue ((analyze A).relations j))) i) hd).symm
  refine ⟨hd ▸ hn i, ?_⟩
  rw [show (fun j => formValue C i (p (vectorValue ((analyze A).relations j))).val /
      formValue C i h.val) = (fun j => (e.symm (b j)).val) from funext hratio]
  exact ⟨hi, by rw [hspan, hL]⟩


open Specs.JointGeometry.PlaneCurveCharts (Indices equation evaluation)
open Specs.JointGeometry.PlaneCurveJets (formEvaluation)
open Specs.JointGeometry.PlaneCurveSectionsAndJets (equationMultiples)
open private aeval_dehomogenize homogeneous_mem_iff_evaluation homogeneous_point_unique
  curveEquation_mem from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D02_05_Lines

set_option maxHeartbeats 1500000 in
theorem jet_at_coordinates : JetAtCoordinates := by
  intro C hIntegral hC hI M m
  obtain ⟨E, hE, hjet⟩ := JointGeometry.PlaneCurveSectionsAndJets.globalSectionsAndJets C hC hI M m
  let r := E.toLinearMap.comp (equationMultiples C m).mkQ
  refine ⟨r, E.surjective.comp (Submodule.mkQ_surjective _), ?_, ?_, ?_⟩
  · rw [LinearMap.ker_comp, LinearEquiv.ker, Submodule.comap_bot, Submodule.ker_mkQ]
  · intro p i
    rw [← chartValue_eq C M p i (modelOpen_eq C M i)]
    apply (JointGeometry.PlaneCurve.chartFrame_bijective C M m i).injective
    change _ • chartFrame C M (m : ℤ) i =
      globalCoefficient C M m i (r p) • chartFrame C M (m : ℤ) i
    exact (hE p i).symm.trans (globalCoefficient_frame C M m i (r p)).symm
  · intro i K _ _ _ _ w hw P hP x
    have hFw := (hP C.degree C.equation.val C.equation.property).mp (curveEquation_mem C P)
    have hF : MvPolynomial.aeval x (equation C i) = 0 :=
      (aeval_dehomogenize i w hw _).trans hFw
    obtain ⟨Q, hQ, hU, ι, hι, hderiv, hsub⟩ := hjet i K x hF
    have heq : P = Q := by
      letI : Algebra ℚ (residueField C Q) := (residueScalars C Q).toAlgebra
      apply homogeneous_point_unique C
      intro d f hf
      rw [hP d f hf, homogeneous_mem_iff_evaluation C Q i hQ f hf,
        ← map_eq_zero_iff ι ι.injective]
      change _ ↔ (ι.toRingHom.comp (evaluation C Q i hQ)) _ = 0
      rw [hι]
      exact Iff.of_eq (congrArg (· = 0) (aeval_dehomogenize i w hw f).symm)
    subst Q
    refine ⟨hderiv, fun j hj => ⟨hU.symm ▸ hQ, fun N p => ?_⟩⟩
    obtain ⟨s, e, J, hinj, hJ, hform, _, _⟩ := hsub j hj N
    rw [← hform, hJ, ← (jet_order C hC hI M m P i (hU.symm ▸ hQ) (r p) N)]
    constructor
    · intro hz
      change jet C M m P i (hU.symm ▸ hQ) N (E (Submodule.Quotient.mk p)) = 0
      apply hinj
      simpa only [TensorProduct.tmul_zero, map_zero] using hz
    · intro hz
      change jet C M m P i (hU.symm ▸ hQ) N (E (Submodule.Quotient.mk p)) = 0 at hz
      rw [hz, TensorProduct.tmul_zero, map_zero]


open JointGeometry.GEO02.IncrementalLinear (value)

theorem stacked_jet_matrix : StackedJetMatrix := by
  intro E n d r encode hencode size rows V _ _ g J x
  classical
  let A := matrix (stackJetMatrix encode size rows g J)
  change A.mulVecLin x = 0 ↔ _
  have htest (i : Fin d) : A.mulVecLin x i = J (rows i).1 (g x) (rows i).2 := by
    have hx : (∑ j, x j • Pi.single j 1) = x := by
      funext j
      simp [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, mul_ite]
    conv_rhs => rw [← hx, map_sum, map_sum]
    simp [A, Matrix.mulVec, dotProduct, matrix, stackJetMatrix,
      vectorValue, hencode, Finset.sum_apply, Pi.smul_apply, mul_comm]
  constructor
  · intro h a
    funext j
    let i := rows.symm ⟨a, j⟩
    have ht := htest i
    have he := rows.apply_symm_apply ⟨a, j⟩
    change rows i = ⟨a, j⟩ at he
    rw [h, he] at ht
    exact ht.symm
  · intro h
    funext i
    rw [htest, h]
    rfl


theorem flatten_jet_correct : FlattenJetCorrect :=
  JointGeometry.GEO02_D02_05_LocalJetCodes.flatten_jet_correct

theorem residue_remainder_correct : RemainderAlgorithmCorrect :=
  ⟨JointGeometry.GEO02_D02_05_LocalJetCodes.residueRemainder,
    fun g p hg => JointGeometry.GEO02_D02_05_LocalJetCodes.residueRemainder_eq g p hg⟩

theorem effective_rationals : EffectiveRationals :=
  JointGeometry.GEO02_D02_05_FormCoordinates.effective_rationals

open JointGeometry.GEO02_D02_05_LocalJetCodes
  (residueOperations residue_operations_correct residue_jet_valid residueJetRows residueRemainder_eq)
open JointGeometry.GEO02_D02_05_LocalJetCodes.ResidueJets (compute)

theorem effective_residue_operations : EffectiveResidueOperations :=
  ⟨residueOperations, @residue_operations_correct⟩

theorem residue_jet_algorithm_correct : ResidueJetAlgorithmCorrect :=
  ⟨compute, @residue_jet_valid⟩

theorem residue_jet_rows_correct : ResidueJetRowsCorrect := by
  refine ⟨residueJetRows, ?_⟩
  intro g hI hg σ hs F f x v N a
  rw [jet_power_basis g hg]
  have hc := (residue_jet_valid (residueOperations g) (AdjoinRoot.mk g)
    (residue_operations_correct g hg) F x v).2 f N
  exact forall_congr' fun j => forall_congr' fun k => by
    unfold residueJetRows
    rw [← hc j, AdjoinRoot.modByMonicHom_mk, residueRemainder_eq _ _ hg]

theorem raw_support_correct : RawSupportCorrect := by
  refine ⟨JointGeometry.GEO02_D02_05_SupportData.rawSupport, ?_⟩
  intro C hC hI hd M input d D hi hD
  have hh := JointGeometry.GEO02_D02_05_SupportData.raw_support_correct C hC hI hd M input d D hi hD
  dsimp only at hh ⊢
  rw [JointGeometry.GEO02_D02_05_SupportData.denominator_code_correct] at hh
  obtain ⟨hh, hzero, s, H, hs, hn, hH, hdom, hv, hp, hw, _, _⟩ := hh
  exact ⟨hh, hzero, s, H, hs, hn, hH, hdom, fun y hy => (hv y hy).1, hp, hw⟩

end

open Specs.JointGeometry.PlaneCurve
open Specs.JointGeometry.PlaneCurveClear
open Specs.JointGeometry.PlaneCurveLines (SupportCode representsSupport)
open Specs.JointGeometry.PlaneCurveRiemannRoch
open Specs.JointGeometry.PlaneCurveSections (Sections)
open Specs.JointGeometry.PlaneCurveSectionsAndJets (equationMultiples)
open Specs.SchemeFoundations.PlaneHypersurfaceTwistSequence (Equation)
open JointGeometry.GEO02.FieldLinear
open JointGeometry.GEO02.IncrementalLinear (value vectorValue)

open JointGeometry.GEO02_D02_05_SupportData (rawSupport denominatorCode)
open JointGeometry.GEO02_D02_05_LocalJetCodes (presentation computeBlock presentation_correct
  computeBlock_correct)
open JointGeometry.GEO02_D02_05_FormCoordinates (degreeExponents numeratorCode equationMatrix
  formEquiv numeratorCode_correct equationMatrix_range)
open JointGeometry.GEO02_D02_05_FormCoordinates.RationalCodes (encodeRat encodedCode
  rational_effective_field)

private def supportEntries (input : InputCode) : List (SupportCode × ℤ) :=
  (rawSupport input).2

private abbrev SupportIndex (input : InputCode) := Fin (supportEntries input).length

private def supportEntry (input : InputCode) (a : SupportIndex input) : SupportCode × ℤ :=
  (supportEntries input).get a

private def jetLength (input : InputCode) (a : SupportIndex input) : ℕ :=
  (supportEntry input a).2.toNat

private abbrev BlockIndex (input : InputCode) (a : SupportIndex input) :=
  Fin (jetLength input a) × Fin (presentation (supportEntry input a).1).modulus.natDegree

private def jetRowIndices (input : InputCode) : List (Σ a : SupportIndex input, BlockIndex input a) :=
  (List.finRange (supportEntries input).length).flatMap fun a =>
    (List.finRange (jetLength input a)).flatMap fun j =>
      (List.finRange (presentation (supportEntry input a).1).modulus.natDegree).map
        fun k => ⟨a, (j, k)⟩

private theorem jetRowIndices_surjective (input : InputCode) :
    Function.Surjective (jetRowIndices input).get := by
  rintro ⟨a, j, k⟩
  apply List.mem_iff_get.mp
  exact List.mem_flatMap.mpr
    ⟨a, List.mem_finRange a, List.mem_flatMap.mpr
      ⟨j, List.mem_finRange j, List.mem_map.mpr ⟨k, List.mem_finRange k, rfl⟩⟩⟩

private def blockRows (input : InputCode) (a : SupportIndex input)
    (f : FormCode) : BlockIndex input a → ℚ :=
  match computeBlock input (supportEntry input a).1 (jetLength input a) with
  | some b => b.rows f
  | none => 0

private def jetMatrix (E : JointGeometry.EffectiveField ℚ)
    (hE : ∀ q, E.toScalarCoding.decode (encodeRat q) = some q)
    (input : InputCode) {m n : ℕ} (B : CodedMatrix E (degreeExponents m).length n) :
    CodedMatrix E (jetRowIndices input).length (rowAnalysis B).nullity :=
  fun j =>
    let f := numeratorCode B (Pi.single j 1)
    Vector.ofFn fun k =>
      let row := (jetRowIndices input).get k
      encodedCode E hE (blockRows input row.1 f row.2)

/-- The input-to-output algorithm uses only the coefficient data and the
rational arithmetic programs. The validity proof of the arithmetic is erased. -/
def computeRiemannRoch (E : JointGeometry.EffectiveField ℚ)
    (hE : ∀ q, E.toScalarCoding.decode (encodeRat q) = some q)
    (input : InputCode) : BasisCode :=
  let lines := (rawSupport input).1
  let m := (lines.map Prod.snd).sum
  let B := equationMatrix E hE input m
  let a := analyze (jetMatrix E hE input B)
  ⟨m, denominatorCode lines, List.ofFn fun j =>
    numeratorCode B (vectorValue (a.relations j))⟩

noncomputable section

attribute [local instance] MvPolynomial.gradedAlgebra

private def liftCoordinatesLinear {E : JointGeometry.EffectiveField ℚ} {d n : ℕ}
    (B : CodedMatrix E d n) : (Fin (rowAnalysis B).nullity → ℚ) →ₗ[ℚ] (Fin d → ℚ) :=
  ∑ j : Fin (rowAnalysis B).nullity,
    (LinearMap.proj j).smulRight (Pi.single ((rowAnalysis B).rejected j) 1)

@[simp] private theorem liftCoordinatesLinear_apply {E : JointGeometry.EffectiveField ℚ}
    {d n : ℕ} (B : CodedMatrix E d n) (x : Fin (rowAnalysis B).nullity → ℚ) :
    liftCoordinatesLinear B x = liftCoordinates B x := by
  simp [liftCoordinatesLinear, liftCoordinates, LinearMap.sum_apply]

/-- The quotient coordinates give homogeneous representatives by choosing the
standard monomials at the rejected rows of the equation matrix. -/
private def numeratorLinear {E : JointGeometry.EffectiveField ℚ} {m n : ℕ}
    (B : CodedMatrix E (degreeExponents m).length n) :
    (Fin (rowAnalysis B).nullity → ℚ) →ₗ[ℚ] Equation ℚ m :=
  (formEquiv m).toLinearMap.comp (liftCoordinatesLinear B)

private theorem numeratorLinear_code {E : JointGeometry.EffectiveField ℚ} {m n : ℕ}
    (B : CodedMatrix E (degreeExponents m).length n) (x : Fin (rowAnalysis B).nullity → ℚ) :
    (numeratorLinear B x).val = (numeratorCode B x).value := by
  simpa [numeratorLinear] using (numeratorCode_correct B x).symm

/-- Each computed coefficient block is the finite-coordinate realization of
the true local jet on the same section quotient. -/
private theorem section_map_and_support_rows
    (C : Data ℚ) [IsIntegral (scheme C)] (hC : IsSmooth C) (hI : IsGeometricallyIntegral C)
    (M : Comparison) (m : ℕ) (input : InputCode) (divisor : RationalDivisorInput C)
    (hinput : RepresentsInput input C divisor) :
    ∃ r : Equation ℚ m →ₗ[ℚ] Sections C M m,
      Function.Surjective r ∧ r.ker = equationMultiples C m ∧
      (∀ p, RepresentsForm C M m p.val (r p)) ∧
      ∀ (a : SupportIndex input) (P : ClosedPoint C),
        representsSupport C (supportEntry input a).1 P →
        ∃ (i : Fin 3) (hi : P.val ∈ modelOpen C M i)
          (J : MvPolynomial (Fin 3) ℚ →ₗ[ℚ] (BlockIndex input a → ℚ)),
          (∀ f, blockRows input a f = J f.value) ∧
          ∀ t : Equation ℚ m, J t.val = 0 ↔
            (↑(jetLength input a : ℤ) : WithTop ℤ) ≤ sectionOrder C hC M m P i hi (r t) := by
  obtain ⟨r, hsurj, hker, hrep, hjet⟩ := jet_at_coordinates C hC hI M m
  refine ⟨r, hsurj, hker, hrep, fun a P hP => ?_⟩
  let code := (supportEntry input a).1
  let p := presentation code
  let N := jetLength input a
  obtain ⟨hm, hirr, hnorm, hhom⟩ := presentation_correct C code P hP
  letI : Fact (Irreducible p.modulus) := ⟨hirr⟩
  letI : Module.Finite ℚ (AdjoinRoot p.modulus) := hm.finite_adjoinRoot
  have hloc := hjet p.chart (AdjoinRoot p.modulus) p.point hnorm P hhom
  obtain ⟨hsome, hblock⟩ := computeBlock_correct input C code hm hinput.2.1 N
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (hsome hloc.1)
  obtain ⟨hd, hrows⟩ := hblock b hb
  obtain ⟨hi, horder⟩ := hloc.2 b.direction hd
  let S := Specs.JointGeometry.PlaneCurveJets.formEvaluation
    C p.chart p.affinePoint b.direction N
  let F := flattenJet (AdjoinRoot.powerBasisAux' hm) N
  let J := F.comp S
  refine ⟨p.chart, hi, J, ?_, fun t => ?_⟩
  · intro f
    unfold blockRows
    have hb' : computeBlock input (supportEntry input a).1 (jetLength input a) = some b := hb
    rw [hb']
    exact (hrows f).1
  · change F (S t.val) = 0 ↔ _
    rw [← map_zero F, (JointGeometry.GEO02_D02_05_LocalJetCodes.flatten_jet_correct (AdjoinRoot.powerBasisAux' hm) N).eq_iff]
    exact horder N t

/-- A matrix constructed by evaluating the coefficient blocks on unit
vectors applies those blocks to every represented section. -/
private theorem jetMatrix_test
    (E : JointGeometry.EffectiveField ℚ)
    (hE : ∀ q, E.toScalarCoding.decode (encodeRat q) = some q)
    (input : InputCode) {m n : ℕ} (B : CodedMatrix E (degreeExponents m).length n)
    (hblocks : ∀ a : SupportIndex input,
      ∃ J : MvPolynomial (Fin 3) ℚ →ₗ[ℚ] (BlockIndex input a → ℚ),
        ∀ f, blockRows input a f = J f.value)
    (x : Fin (rowAnalysis B).nullity → ℚ) :
    (matrix (jetMatrix E hE input B)).mulVecLin x = 0 ↔
      ∀ a : SupportIndex input, blockRows input a (numeratorCode B x) = 0 := by
  let A := matrix (jetMatrix E hE input B)
  change A.mulVecLin x = 0 ↔ _
  have htest (k : Fin (jetRowIndices input).length) :
      A.mulVecLin x k =
        blockRows input ((jetRowIndices input).get k).1 (numeratorCode B x)
          ((jetRowIndices input).get k).2 := by
    let row := (jetRowIndices input).get k
    obtain ⟨J, hJ⟩ := hblocks row.1
    have hcol (j : Fin (rowAnalysis B).nullity) :
        A k j = J (numeratorLinear B (Pi.single j 1)).val row.2 := by
      simp [A, matrix, jetMatrix, vectorValue, numeratorLinear_code]
      exact congrFun (hJ (numeratorCode B (Pi.single j 1))) row.2
    change A.mulVecLin x k = blockRows input row.1 (numeratorCode B x) row.2
    rw [hJ, ← numeratorLinear_code]
    let p := numeratorLinear B
    let L := (LinearMap.proj row.2).comp (J.comp
      ((MvPolynomial.homogeneousSubmodule (Fin 3) ℚ m).subtype.comp p))
    change A.mulVecLin x k = L x
    have hx : (∑ j, x j • Pi.single j 1) = x := by
      funext j
      simp [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, mul_ite]
    conv_rhs => rw [← hx, map_sum]
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, hcol, map_smul, smul_eq_mul]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  constructor
  · intro h a
    funext row
    obtain ⟨k, hk⟩ := jetRowIndices_surjective input ⟨a, row⟩
    have he := htest k
    rw [h, hk] at he
    exact he.symm
  · intro h
    funext k
    rw [htest, h]
    rfl

private theorem isRatioBasis_reindex
    (C : Data ℚ) [IsIntegral (scheme C)] (hC : IsSmooth C)
    (D : Divisor C) (m : ℕ) (h : Equation ℚ m) {n n' : ℕ}
    (p : Fin n → Equation ℚ m) (e : Fin n' ≃ Fin n) (hp : IsRatioBasis C hC D m h p) :
    IsRatioBasis C hC D m h (p ∘ e) := by
  intro i hi
  letI : Module ℚ (functionField C) := Module.compHom _ (fieldScalars C)
  let f := fun j => formValue C i (p j).val / formValue C i h.val
  obtain ⟨hden, hind, hspan⟩ := hp i
  change formValue C i h.val ≠ 0 ∧ LinearIndependent ℚ (f ∘ e) ∧ _
  have hrange : Set.range (f ∘ e) = Set.range f := by
    rw [Set.range_comp, e.range_eq_univ, Set.image_univ]
  refine ⟨hden, hind.comp e e.injective, ?_⟩
  change (Submodule.span ℚ (Set.range (f ∘ e)) : Set (functionField C)) = riemannRoch C hC D
  rw [hrange]
  exact hspan

set_option maxHeartbeats 1800000 in
theorem computeRiemannRoch_correct (E : JointGeometry.EffectiveField ℚ)
    (hE : ∀ q, E.toScalarCoding.decode (encodeRat q) = some q) :
    ComputesRiemannRoch (computeRiemannRoch E hE) := by
  intro input C hd hC hI divisor D hinput hD
  classical
  letI : GeometricallyIntegral (structureMap C) := hI
  letI : IsIntegral (scheme C) := GeometricallyIntegral.isIntegral_of_subsingleton (structureMap C)
  obtain ⟨M⟩ := JointGeometry.PlaneCurve.comparison_exists ℚ
  let lines := (rawSupport input).1
  let m := (lines.map Prod.snd).sum
  let den := denominatorCode lines
  obtain ⟨hhom, hempty, s, H, hform, hn, hH, hdom, hvalid, _, _, hcoeff, hcover⟩ :=
    JointGeometry.GEO02_D02_05_SupportData.raw_support_correct C hC hI hd M input divisor D hinput hD
  let h : Equation ℚ m := ⟨den.value, hhom⟩
  obtain ⟨r, hsurj, hker, hrep, hrows⟩ :=
    section_map_and_support_rows C hC hI M m input divisor hinput
  let B := equationMatrix E hE input m
  let u := r.comp (formEquiv m).toLinearMap
  have hu : Function.Surjective u := hsurj.comp (formEquiv m).surjective
  have hBu : u.ker = (matrix B).mulVecLin.range := by
    change (r.comp (formEquiv m).toLinearMap).ker = _
    rw [LinearMap.ker_comp, hker, ← equationMatrix_range E hE input C divisor hinput m,
      Submodule.comap_map_eq_of_injective (formEquiv m).injective]
  obtain ⟨g, hg⟩ := section_coordinates B u hu hBu
  let p := numeratorLinear B
  have hg' (x : Fin (rowAnalysis B).nullity → ℚ) : g x = r (p x) := by
    simpa [p, numeratorLinear, u] using hg x
  have hrowMap (a : SupportIndex input) :
      ∃ J : MvPolynomial (Fin 3) ℚ →ₗ[ℚ] (BlockIndex input a → ℚ),
        ∀ f, blockRows input a f = J f.value := by
    obtain ⟨⟨P, hP⟩, _⟩ := hvalid (supportEntry input a) (List.get_mem _ _)
    obtain ⟨_, _, J, hJ, _⟩ := hrows a P hP
    exact ⟨J, hJ⟩
  let A := jetMatrix E hE input B
  have hA (x : Fin (rowAnalysis B).nullity → ℚ) :
      (matrix A).mulVecLin x = 0 ↔ ∀ P ∈ (H - D).support,
        ∃ (i : Fin 3) (hi : P.val ∈ modelOpen C M i),
          jet C M m P i hi ((H - D) P).toNat (g x) = 0 := by
    rw [jetMatrix_test E hE input B hrowMap x]
    constructor
    · intro hz P hP
      obtain ⟨y, hy, hrP⟩ := (hcover P).mp hP
      obtain ⟨a, ha⟩ := List.mem_iff_get.mp hy
      change supportEntry input a = y at ha
      have hPa : representsSupport C (supportEntry input a).1 P := ha.symm ▸ hrP
      have hlen : jetLength input a = ((H - D) P).toNat := by
        exact congrArg Int.toNat (hcoeff P (supportEntry input a) (List.get_mem _ _) hPa)
      obtain ⟨i, hi, J, hJ, horder⟩ := hrows a P hPa
      have hj : J (p x).val = 0 := by
        rw [numeratorLinear_code, ← hJ]
        exact hz a
      refine ⟨i, hi, ?_⟩
      rw [hg' x, ← hlen]
      exact (jet_order C hC hI M m P i hi (r (p x)) _).mpr ((horder (p x)).mp hj)
    · intro hz a
      obtain ⟨⟨P, hP⟩, _⟩ := hvalid (supportEntry input a) (List.get_mem _ _)
      have ha : P ∈ (H-D).support := (hcover P).mpr
        ⟨supportEntry input a, List.get_mem _ _, hP⟩
      have hlen : jetLength input a = ((H - D) P).toNat := by
        exact congrArg Int.toNat (hcoeff P (supportEntry input a) (List.get_mem _ _) hP)
      obtain ⟨j, hj, hzj⟩ := hz P ha
      obtain ⟨i, hi, J, hJ, horder⟩ := hrows a P hP
      rw [hg' x, ← hlen] at hzj
      have ho := (jet_order C hC hI M m P j hj (r (p x)) _).mp hzj
      rw [← section_order_in_charts C hC M m s (r (p x)) H hH hn P i j hi hj] at ho
      rw [hJ, ← numeratorLinear_code]
      exact (horder (p x)).mpr ho
  have hbasis := ratio_basis_from_jets C hC hI M m D H h s A g p hform hH hdom hn
    (fun x => hg' x ▸ hrep (p x)) hA
  let a := analyze A
  let num := fun j : Fin a.nullity => numeratorCode B (vectorValue (a.relations j))
  let nums := List.ofFn num
  have helen : nums.length = a.nullity := by simp [nums]
  let e := finCongr helen
  let t := fun j : Fin a.nullity => p (vectorValue (a.relations j))
  change ∃ (h' : Equation ℚ m) (p' : Fin nums.length → Equation ℚ m),
    h'.val = den.value ∧ (∀ j, (p' j).val = (nums.get j).value) ∧
    (positiveSupport C D = ∅ → m = 0 ∧ h'.val = 1) ∧ IsRatioBasis C hC D m h' p'
  refine ⟨h, t ∘ e, rfl, ?_, hempty, isRatioBasis_reindex C hC D m h t e hbasis⟩
  intro j
  change (p (vectorValue (a.relations (e j)))).val = (nums.get j).value
  rw [numeratorLinear_code]
  change (num (e j)).value = ((List.ofFn num).get j).value
  rw [List.get_ofFn]
  rfl

/-- An exact finite algorithm computes a basis of the Riemann–Roch space
as homogeneous ratios for every valid rationally supported input. -/
theorem computing_riemann_roch : ComputingRiemannRoch := by
  obtain ⟨E, hE⟩ := rational_effective_field
  exact ⟨computeRiemannRoch E hE, computeRiemannRoch_correct E hE⟩

end

end JointGeometry.PlaneCurveRiemannRoch
