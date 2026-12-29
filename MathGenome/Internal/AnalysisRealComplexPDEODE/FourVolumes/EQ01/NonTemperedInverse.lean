import Mathlib.Algebra.MvPolynomial.CommRing
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.NonTemperedInverse
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.Fundamental
import MathGenome.Internal.FourierSobolev.P102.Trace.OrdinaryTraceMap
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.Fourier.TemperedExamples
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

noncomputable section
namespace FourVolumes.EQ01.NonTemperedInverse
open MeasureTheory Set Filter TopologicalSpace P102.U4
open ExpandedFA.Fourier.Examples ExpandedFA.Distributions
open scoped Topology ContDiff
private abbrev L := P102.Trace.Ordinary.lineIsometry
private abbrev V := P201.Space 1
private abbrev D := P201.Test ℂ (⊤ : P201.Domain 1)

/-- The regular distribution density for the forward inverse of ∂ - 1. -/
private def weight : V → ℂ :=
  {x : V | 0 < x 0}.indicator (fun x => (Real.exp (x 0) : ℂ))

private def E := regularDistribution ⊤ weight

private theorem pair (φ : D) :
    E φ = ∫ t in Ioi (0 : ℝ), (Real.exp t : ℂ) * φ (L t) := by
  have hw : LocallyIntegrable weight volume := by
    apply LocallyIntegrable.indicator
    · apply Continuous.locallyIntegrable
      fun_prop
    · exact measurableSet_lt measurable_const (by fun_prop)
  rw [E, regular_pairing 1 ℂ ⊤ weight (hw.locallyIntegrableOn _) φ, Opens.coe_top,
    Measure.restrict_univ, ← L.measurePreserving.integral_comp L.toHomeomorph.measurableEmbedding,
    ← integral_indicator measurableSet_Ioi]
  apply integral_congr_ae
  filter_upwards with t
  change (if 0 < t then (Real.exp t : ℂ) else 0) * φ (L t) = _
  simp [Set.indicator, ite_mul]

private abbrev dφ (φ : D) : D := testPartialWord ⊤ [0] φ

private theorem parts (φ : D) : E (φ + dφ φ) = -φ 0 := by
  let f (t : ℝ) := (Real.exp t : ℂ) * φ (L t)
  have hc : HasCompactSupport f :=
    (φ.hasCompactSupport.comp_homeomorph L.toHomeomorph).mul_left
  have hs : ContDiff ℝ 1 f := by
    exact (Complex.ofRealCLM.contDiff.comp (Real.contDiff_exp)).mul
      ((φ.contDiff.of_le (by simp)).comp L.contDiff)
  have hd (t : ℝ) : deriv f t = (Real.exp t : ℂ) * (φ + dφ φ) (L t) := by
    have hL : HasDerivAt L (P102.U4.coordinateVector 1 0) t := by
      have he : P102.U4.coordinateVector 1 0 = L 1 := by
        ext i
        fin_cases i
        simp [P102.U4.coordinateVector, L, P102.Trace.Ordinary.linePoint]
      rw [he]
      exact L.toContinuousLinearEquiv.toContinuousLinearMap.hasDerivAt
    have h := ((φ.contDiff.differentiable (by simp) (L t)).hasFDerivAt.comp_hasDerivAt t hL)
    rw [show f = (fun y : ℝ => (Real.exp y : ℂ)) * (⇑φ ∘ ⇑L) by rfl]
    rw [((Real.hasDerivAt_exp t).ofReal_comp.mul h).deriv]
    change _ = _ * (φ (L t) + testPartialWord ⊤ [0] φ (L t))
    rw [testPartialWord_coe, mul_add]
    rfl
  rw [pair]
  simp_rw [← hd]
  rw [hc.integral_Ioi_deriv_eq hs]
  simp only [f, map_zero, Real.exp_zero, Complex.ofReal_one, one_mul]

open MvPolynomial
private def P : MvPolynomial (Fin 1) ℂ := X 0 - 1
private abbrev a : Fin 1 →₀ ℕ := Finsupp.single 0 1
private theorem ha : a ≠ 0 := by simp [a]
private theorem supp : P.support = {a, 0} := by
  ext m
  rw [mem_support_iff]
  simp only [P, coeff_sub, coeff_X, coeff_one, Finset.mem_insert, Finset.mem_singleton]
  change (if a = m then (1 : ℂ) else 0) - (if 0 = m then 1 else 0) ≠ 0 ↔ _
  by_cases h : a = m
  · subst m; simp [Ne.symm ha]
  by_cases h' : 0 = m
  · subst m; simp
  simp [h, h', Ne.symm h, Ne.symm h']

private theorem inverse : Fundamental.Spec.IsFundamentalSolution P E := by
  unfold Fundamental.Spec.IsFundamentalSolution Fundamental.Spec.Operator
  rw [supp, Finset.sum_insert (by simp), Finset.sum_singleton]
  have h1 : P.coeff a = 1 := by simp [P, coeff_X, coeff_one, Ne.symm ha, a]
  have h0 : P.coeff 0 = -1 := by simp [P, coeff_X]
  rw [h1, h0, one_smul, show a = Finsupp.single 0 1 by rfl, Finsupp.toMultiset_single, one_smul, map_zero]
  apply ContinuousLinearMap.ext
  intro φ
  change distributionPartial {0} E φ + (-1 : ℂ) * (distributionPartial 0 E φ) = φ 0
  simp [distributionPartial, testPartialWord]
  have h := parts φ
  rw [map_add] at h
  rw [← neg_eq_iff_eq_neg.mpr h]
  simp [dφ, testPartialWord, add_comm]

private abbrev A := EuclideanSpace.equiv (Fin 1) ℝ
private abbrev Bump := Tests ℝ (⊤ : Opens (Domain 1))

private def shifted (b : Bump) (n : ℕ) : D where
  toFun x := scalarCutoff ℂ (dampedRealTest b n) (A x)
  contDiff' := (scalarCutoff ℂ (dampedRealTest b n)).contDiff.comp A.contDiff
  hasCompactSupport' :=
    (scalarCutoff ℂ (dampedRealTest b n)).hasCompactSupport.comp_homeomorph A.toHomeomorph
  tsupport_subset' := subset_univ _

private def g (b : Bump) (t : ℝ) := Real.exp (t+1) * b (A (L t))

/-- Translation by n+1 keeps the bump on the positive half-line. Its damping
exactly cancels the exponential growth, leaving a fixed pairing. -/
private theorem shifted_pair (b : Bump) (hs : tsupport b ⊆ Metric.ball 0 1) (n : ℕ) :
    E (shifted b n) = ((∫ t, g b t : ℝ) : ℂ) := by
  rw [pair, ← integral_indicator measurableSet_Ioi, ← integral_complex_ofReal,
    ← integral_sub_right_eq_self (fun t => (g b t : ℂ)) ((n : ℝ)+1)]
  apply integral_congr_ae
  filter_upwards with t
  let u := t - ((n : ℝ)+1)
  change (Ioi (0 : ℝ)).indicator (fun s => (Real.exp s : ℂ) * (shifted b n) (L s)) t =
    ↑(Real.exp (u+1) * b (A (L u)))
  by_cases ht : 0 < t
  · rw [indicator_of_mem (show t ∈ Ioi (0 : ℝ) from ht)]
    change (Real.exp t : ℂ) * ↑(Real.exp (-(n : ℝ)) * b (A (L u))) = _
    rw [← Complex.ofReal_mul, ← mul_assoc, ← Real.exp_add, show t + -(n : ℝ) = u + 1 by
      unfold u; ring]
  · rw [indicator_of_notMem (show t ∉ Ioi (0 : ℝ) from ht)]
    have hb : b (A (L u)) = 0 := by
      by_contra h
      have hu := hs (show A (L u) ∈ tsupport b from subset_tsupport b h)
      rw [Metric.mem_ball, dist_zero_right] at hu
      change ‖fun _ : Fin 1 => u‖ < 1 at hu
      rw [pi_norm_const, Real.norm_eq_abs] at hu
      unfold u at hu
      linarith [(abs_lt.mp hu).1, Nat.cast_nonneg (α := ℝ) n]
    rw [hb, mul_zero, Complex.ofReal_zero]

private theorem no_extension : E ∉ Set.range (restrictSchwartzStrong 1 ℂ) := by
  rintro ⟨T, hT⟩
  obtain ⟨b, hs, hc, hd, hr, h0⟩ :=
    exists_contDiff_tsupport_subset (n := (⊤ : ℕ∞))
      (Metric.ball_mem_nhds (0 : Domain 1) (by norm_num : (0 : ℝ) < 1))
  let B : Bump := ⟨b, hd, hc, subset_univ _⟩
  have hg : Continuous (g B) :=
    (Real.continuous_exp.comp (continuous_id.add continuous_const)).mul
      (B.continuous.comp (A.continuous.comp L.continuous))
  have hgc : HasCompactSupport (g B) :=
    ((hc.comp_homeomorph A.toHomeomorph).comp_homeomorph L.toHomeomorph).mul_left
  have hp : 0 < ∫ t, g B t :=
    integral_pos_of_integrable_nonneg_nonzero hg (hg.integrable_of_hasCompactSupport hgc)
      (fun t => mul_nonneg (Real.exp_pos _).le (hr ⟨_, rfl⟩).1)
      (x := 0) (by simp only [g, map_zero]; change Real.exp _ * b 0 ≠ 0; simp [h0, Real.exp_ne_zero])
  have hz : Tendsto (fun n => T (testSchwartz ℂ (scalarCutoff ℂ (dampedRealTest B n))))
      atTop (𝓝 (T 0)) := T.continuous.continuousAt.tendsto.comp (damped_tests_tendsto_zero ℂ B)
  have he (n : ℕ) : T (testSchwartz ℂ (scalarCutoff ℂ (dampedRealTest B n))) =
      ((∫ t, g B t : ℝ) : ℂ) := by
    change restrictSchwartzStrong 1 ℂ T (shifted B n) = _
    rw [hT, shifted_pair B hs]
  simp_rw [he, map_zero] at hz
  exact (Complex.ofReal_ne_zero.mpr hp.ne') (tendsto_nhds_unique tendsto_const_nhds hz)

theorem exists_inverse : Spec.statement := by
  refine ⟨1, le_rfl, P, ?_, E, inverse, no_extension⟩
  intro h
  have hh : a ∈ P.support := by rw [supp]; simp
  simp [h] at hh

end FourVolumes.EQ01.NonTemperedInverse
