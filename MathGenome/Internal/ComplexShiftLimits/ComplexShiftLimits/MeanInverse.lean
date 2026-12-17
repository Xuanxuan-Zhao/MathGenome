import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.MeanInverse
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.MeanPeak
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.EulerDistance

open scoped BigOperators

namespace ComplexShiftLimits

private theorem phaseSeries_eq_LSeries (v : ShiftSpec.Phase) {s : ℝ}
    (t : ℝ) (hs : 1 < s) :
    EulerDistanceSpec.phaseSeries v s t =
      LSeries (fun n => (v n : ℂ)) ((s : ℂ) + (t : ℂ) * Complex.I) := by
  have hre : 1 < ((s : ℂ) + (t : ℂ) * Complex.I).re := by
    simpa using hs
  rw [phaseSeries_eq_dirichletSeries v t hs, LSeries]
  apply tsum_congr
  intro n
  rw [LSeries.term_of_ne_zero' (Complex.ne_zero_of_one_lt_re hre), Complex.cpow_neg,
    div_eq_mul_inv]

private theorem boundedCutoff_delta_le {N K : ℕ} (hNK : N < K) (v w : ShiftSpec.Phase) :
    ShiftSpec.delta N v w ≤ 4 * (K : ℝ) := by
  change (∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime,
    ‖(v p : ℂ) - (w p : ℂ)‖ ^ 2 / (p : ℝ)) ≤ _
  calc
    _ ≤ ∑ _p ∈ (Finset.Icc 1 N).filter Nat.Prime, (4 : ℝ) := by
      apply Finset.sum_le_sum
      intro p hp
      have hp₁ : (1 : ℝ) ≤ (p : ℝ) := by
        exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
      have hnorm : ‖(v p : ℂ) - (w p : ℂ)‖ ≤ 2 := by
        simpa only [Circle.norm_coe, one_add_one_eq_two] using norm_sub_le (v p : ℂ) (w p : ℂ)
      refine (div_le_self (sq_nonneg _) hp₁).trans ?_
      nlinarith [norm_nonneg ((v p : ℂ) - (w p : ℂ))]
    _ ≤ ∑ _p ∈ Finset.range K, (4 : ℝ) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro p hp
        exact Finset.mem_range.mpr ((Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2.trans_lt hNK)
      · intro p hp h
        norm_num
    _ = _ := by simp [mul_comm]

theorem meanInverse : MeanInverseSpec.meanInverseStatement := by
  intro δ hδ
  obtain ⟨η, T, N₀, hη, hT, _, hpeak⟩ := MeanPeak.meanPeak δ hδ
  obtain ⟨D, _, hdist⟩ := distanceSeriesComparison.2 η hη
  let K := max N₀ 3
  refine ⟨max T (max D (4 * (K : ℝ))), ?_⟩
  intro N _ v hv
  by_cases hN : K ≤ N
  · have hN₀ : N₀ ≤ N := (le_max_left N₀ 3).trans hN
    have hN₃ : 3 ≤ N := (le_max_right N₀ 3).trans hN
    have hx : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN₃
    obtain ⟨t, ht, hseries⟩ := hpeak N hN₀ v hv
    have hs : 1 < EulerDistanceSpec.sigma (N : ℝ) :=
      lt_add_of_pos_right 1 (inv_pos.mpr (Real.log_pos (by linarith)))
    have hphase : η * Real.log (N : ℝ) ≤
        ‖EulerDistanceSpec.phaseSeries v (EulerDistanceSpec.sigma (N : ℝ)) t‖ := by
      rw [phaseSeries_eq_LSeries v t hs]
      simpa only [EulerDistanceSpec.sigma, one_div] using hseries
    have hdelta : ShiftSpec.delta N v (ShiftSpec.twist t) ≤ D := by
      simpa only [Nat.floor_natCast] using hdist (N : ℝ) hx v t hphase
    exact ⟨t, ht.trans (le_max_left _ _),
      hdelta.trans ((le_max_left _ _).trans (le_max_right _ _))⟩
  · refine ⟨0, ?_, ?_⟩
    · simpa only [abs_zero] using hT.le.trans (le_max_left T (max D (4 * (K : ℝ))))
    · exact (boundedCutoff_delta_le (lt_of_not_ge hN) v _).trans
        ((le_max_right _ _).trans (le_max_right _ _))

end ComplexShiftLimits
