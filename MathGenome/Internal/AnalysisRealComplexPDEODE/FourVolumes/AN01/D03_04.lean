import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN01.CesaroWeights
open Filter SingleVariableAnalysis
open scoped Topology

namespace FourVolumes.AN01

private noncomputable def weight (r : ℝ) (n : ℕ) : ℝ :=
  (1 - r)^2 * ((n : ℝ) + 1) * r^n

private theorem weightedLimit {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ → E} {S : E} (hm : Tendsto m atTop (𝓝 S)) (A : ℝ → E)
    (hA : ∀ r : ℝ, 0 < r → r < 1 → HasSum (fun n => weight r n • m n) (A r)) :
    Tendsto A (𝓝[<] (1 : ℝ)) (𝓝 S) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hp := half_pos hε
  obtain ⟨N, hN⟩ := eventually_atTop.1 (Metric.tendsto_nhds.mp hm _ hp)
  let b (n : ℕ) (r : ℝ) := if n < N then weight r n * ‖m n - S‖ else 0
  have hb : Tendsto (fun r => ∑ n ∈ Finset.range N, b n r) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
    have hc : Continuous (fun r => ∑ n ∈ Finset.range N, b n r) := by
      apply continuous_finsetSum
      intro n hn
      simp only [b, if_pos (Finset.mem_range.mp hn), weight]
      fun_prop
    simpa [b, weight] using hc.continuousWithinAt (x := (1 : ℝ)) (s := Set.Iio 1) |>.tendsto
  filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1),
    hb.eventually (gt_mem_nhds hp)] with r hr hsmall
  obtain ⟨hw, hsum⟩ := cesaroWeightMass r hr.1 hr.2
  change ∀ n, 0 ≤ weight r n at hw
  change HasSum (weight r) 1 at hsum
  have hfin : HasSum (fun n => b n r) (∑ n ∈ Finset.range N, b n r) :=
    hasSum_sum_of_ne_finset_zero fun n hn => if_neg (mt Finset.mem_range.mpr hn)
  have hconst := hsum.smul_const S
  rw [one_smul] at hconst
  rw [dist_eq_norm]
  refine lt_of_le_of_lt (((hA r hr.1 hr.2).sub hconst).norm_le_of_bounded
    (hfin.add (hsum.mul_right (ε/2))) ?_) ?_
  · intro n
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hw n)]
    by_cases hn : n < N
    · simp only [b, if_pos hn]
      exact le_add_of_nonneg_right (mul_nonneg (hw n) hp.le)
    · simp only [b, if_neg hn, zero_add]
      apply mul_le_mul_of_nonneg_left _ (hw n)
      rw [← dist_eq_norm]
      exact (hN n (le_of_not_gt hn)).le
  · change (∑ n ∈ Finset.range N, b n r) < ε / 2 at hsmall
    rw [one_mul]
    exact (add_lt_add_left hsmall _).trans_eq (add_halves ε)

theorem realAbel_of_cesaro (a : ℕ → ℝ) (S : ℝ) (h : RealSeriesCesaroHasSum a S) :
    RealAbelHasSum a S := by
  have hm := (realSeriesCesaroHasSum_iff a S).mp h
  obtain ⟨C, hC⟩ := hm.norm.bddAbove_range
  have hw := realCesaroWeights a ⟨C, fun n => hC (Set.mem_range_self n)⟩
  let A (r : ℝ) := (1 - r)^2 * ∑' n : ℕ, ((n : ℝ) + 1) * realSeriesCesaroMean a n * r^n
  refine ⟨A, fun r hr h1 => (hw r hr h1).2.2.2, weightedLimit hm A ?_⟩
  intro r hr h1
  have ht := ((realAbsolute_iff_summable_norm _).mp (hw r hr h1).1).of_norm
  apply (ht.hasSum.mul_left ((1 - r)^2)).congr_fun
  intro n
  rw [smul_eq_mul, weight]
  ring

theorem complexAbel_of_cesaro (a : ℕ → ℂ) (S : ℂ) (h : ComplexSeriesCesaroHasSum a S) :
    ComplexAbelHasSum a S := by
  have hm := (complexSeriesCesaroHasSum_iff a S).mp h
  obtain ⟨C, hC⟩ := hm.norm.bddAbove_range
  have hw := complexCesaroWeights a ⟨C, fun n => hC (Set.mem_range_self n)⟩
  let A (r : ℝ) := (1 - (r : ℂ))^2 * ∑' n : ℕ, ((n : ℂ) + 1) * complexSeriesCesaroMean a n * (r : ℂ)^n
  refine ⟨A, fun r hr h1 => (hw r hr h1).2.2.2, weightedLimit hm A ?_⟩
  intro r hr h1
  have ht := ((complexAbsolute_iff_summable_norm _).mp (hw r hr h1).1).of_norm
  apply (ht.hasSum.mul_left ((1 - (r : ℂ))^2)).congr_fun
  intro n
  rw [Complex.real_smul, weight]
  push_cast
  ring

end FourVolumes.AN01
