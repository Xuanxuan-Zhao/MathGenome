import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN15.C02_EULER
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN15.C02_GAMMA_MOMENT
import Mathlib.Topology.Algebra.Order.Floor

open MeasureTheory Set Filter Topology

namespace JointExpansions.AN15

theorem eulerDivergence : Specs.JointExpansions.AN15.eulerDivergence := by
  intro K inst h hh a ha
  have ht : Tendsto (fun n : ℕ => (-1 : K)^n * n.factorial * h^n) atTop (𝓝 0) := by
    simpa [Function.comp_def, Finset.sum_range_succ] using
      (ha.comp (tendsto_add_atTop_nat 1)).sub ha
  have hp := norm_ne_zero_iff.mpr hh
  have hz : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 0) := by
    have t := ht.norm.mul (FloorSemiring.tendsto_pow_div_factorial_atTop ‖h‖⁻¹)
    rw [norm_zero, zero_mul] at t
    apply t.congr
    intro n
    simp only [norm_mul, norm_pow, norm_neg, norm_one, RCLike.norm_natCast, one_pow,
      one_mul, inv_pow]
    have hn : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
    field_simp
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hz)

private lemma factorialMoment (n : ℕ) :
    IntegrableOn (fun s : ℝ => Real.exp (-s) * s^n) (Ioi 0) ∧
    (∫ s : ℝ in Ioi 0, Real.exp (-s) * s^n) = n.factorial := by
  obtain ⟨hi, he⟩ := gammaIntegral (n + 1) (by positivity)
  rw [gammaFactorial n] at he
  simpa [Real.rpow_natCast] using And.intro hi he.symm

private noncomputable def weight (h : ℝ) (n : ℕ) (s : ℝ) :=
  Real.exp (-s) * s^n / (1 + h*s)

private lemma weightBounds {h s : ℝ} (hh : 0 < h) (hs : 0 < s) (n : ℕ) :
    0 ≤ weight h n s ∧ weight h n s ≤ Real.exp (-s) * s^n := by
  unfold weight
  exact ⟨by positivity, div_le_self (by positivity) (by simp [le_of_lt (mul_pos hh hs)])⟩

private lemma weightInt {h : ℝ} (hh : 0 < h) (n : ℕ) :
    IntegrableOn (weight h n) (Ioi 0) := by
  refine Integrable.mono' (factorialMoment n).1 (by apply Measurable.aestronglyMeasurable; unfold weight; fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  obtain ⟨hp, hb⟩ := weightBounds hh hs n
  rwa [Real.norm_eq_abs, abs_of_nonneg hp]

private noncomputable def momentE (h : ℝ) (n : ℕ) :=
  ∫ s : ℝ in Ioi 0, weight h n s

private lemma momentStep {h : ℝ} (hh : 0 < h) (n : ℕ) :
    momentE h n = n.factorial - h * momentE h (n+1) := by
  apply eq_sub_iff_add_eq.mpr
  unfold momentE
  rw [← integral_const_mul, ← integral_add (weightInt hh n)
    ((weightInt hh (n+1)).const_mul h), ← (factorialMoment n).2]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro s hs
  change 0 < s at hs
  unfold weight
  have hd : 0 < 1 + h*s := by positivity
  field_simp
  ring

theorem eulerExpansion : Specs.JointExpansions.AN15.eulerExpansion := by
  intro h hh
  refine ⟨by simpa [weight] using (show IntegrableOn (fun s => weight h 0 s) (Ioi 0) from weightInt hh 0), ?_⟩
  intro N
  refine ⟨(-1 : ℝ)^N * h^N * momentE h N, ?_, ?_⟩
  · induction N with
    | zero => simp [momentE, weight]
    | succ n ih =>
      rw [ih, momentStep hh n, Finset.sum_range_succ]
      ring
  have hn : 0 ≤ momentE h N := by
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    exact (weightBounds hh hs N).1
  have hb : momentE h N ≤ N.factorial := by
    rw [← (factorialMoment N).2]
    refine integral_mono_ae (weightInt hh N) (factorialMoment N).1 ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    exact (weightBounds hh hs N).2
  rw [← mul_assoc, ← mul_assoc, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_mul,
    mul_comm (h ^ N)]
  exact ⟨by positivity, mul_le_mul_of_nonneg_right hb (by positivity)⟩

end JointExpansions.AN15
