import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.LogProduct
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.PartialLog
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.Compact

open Filter
open scoped BigOperators Topology

namespace OrdinaryV89

private noncomputable def prefixPartition (N : ℕ) : IntervalPartition N := by
  classical
  by_cases hN : 1 ≤ N
  · let I : IntegerInterval := ⟨1, N, hN⟩
    exact ⟨{I}, by simp [Set.pairwiseDisjoint_singleton],
      by simp [I, IntegerInterval.indices, LocalUniformity.initialSegment]⟩
  · have hzero : N = 0 := by omega
    exact ⟨∅, by simp [Set.pairwiseDisjoint_empty],
      by simp [hzero, LocalUniformity.initialSegment]⟩

private theorem prefixPartition_intervals {N : ℕ} (hN : 1 ≤ N) :
    (prefixPartition N).intervals = {⟨1, N, hN⟩} := by
  simp [prefixPartition, hN]

private theorem prefixPartition_sublinear : SublinearPartitionCount prefixPartition := by
  unfold SublinearPartitionCount
  refine tendsto_one_div_atTop_nhds_zero_nat.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
  simp [prefixPartition_intervals hN]

theorem log_product_of_M : LogProductSpec.logProductStatement := by
  intro B hB hM Y _ _ _ T hT hentropy f a ha
  let row (y : Y) : ArithmeticSequence := fun n => B n * a n * f ((T^[n]) y)
  have hprefix (ε : ℝ) (hε : 0 < ε) :
      ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ y : Y, ‖prefixAverage (N : ℝ) (row y) - 0‖ < ε := by
    have hlim := hM Y T hT hentropy f a ha prefixPartition prefixPartition_sublinear
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (Metric.tendsto_nhds.1 hlim ε hε)
    refine ⟨max 1 N₀, fun N hN y => ?_⟩
    have hpos : 1 ≤ N := (le_max_left _ _).trans hN
    let I : IntegerInterval := ⟨1, N, hpos⟩
    let sums (z : Y) : ℂ := ∑ n ∈ I.indices, a n * (B n * f ((T^[n - 1]) z))
    have hcontinuous : Continuous sums :=
      continuous_finsetSum _ fun n _ =>
        continuous_const.mul (continuous_const.mul (f.continuous.comp (hT.iterate _)))
    have hbounded : BddAbove (Set.range fun z : Y => ‖sums z‖) :=
      (isCompact_range hcontinuous.norm).bddAbove
    have hmean : piecewiseAverage T a (fun n z => B n * f z) (prefixPartition N) =
        (⨆ z : Y, ‖sums z‖) / (N : ℝ) := by
      simp only [piecewiseAverage, prefixPartition_intervals hpos, Finset.sum_singleton]
      rfl
    have hs := hN₀ N ((le_max_right _ _).trans hN)
    rw [dist_zero_right, Real.norm_eq_abs, hmean] at hs
    have hsum : (∑ n ∈ prefixIndices (N : ℝ), row y n) = sums (T y) := by
      simp only [prefixIndices, Nat.floor_natCast, LocalUniformity.initialSegment,
        sums, I, IntegerInterval.indices]
      refine Finset.sum_congr rfl fun n hn => ?_
      have hn' : 1 ≤ n := (Finset.mem_Icc.mp hn).1
      have hiter : (T^[n - 1]) (T y) = (T^[n]) y := by
        rw [← Function.iterate_succ_apply, show (n - 1).succ = n by omega]
      rw [hiter]
      change B n * a n * _ = a n * (B n * _)
      ring
    rw [sub_zero, prefixAverage, hsum, norm_div, Complex.norm_real, Real.norm_natCast]
    exact ((div_le_div_of_nonneg_right (le_ciSup hbounded (T y))
      (Nat.cast_nonneg N)).trans (le_abs_self _)).trans_lt hs
  obtain ⟨A, hA, haBound⟩ := ha.1
  obtain ⟨F, hF⟩ := (isCompact_range f.continuous.norm).bddAbove
  have hfBound (y : Y) : ‖f y‖ ≤ F := hF (Set.mem_range_self y)
  have hFnonneg : 0 ≤ F := (norm_nonneg _).trans (hfBound (Classical.choice ‹Nonempty Y›))
  have hrow (y : Y) (n : ℕ) (hn : 0 < n) : ‖row y n‖ ≤ A * F := by
    simp only [row, norm_mul]
    calc
      ‖B n‖ * ‖a n‖ * ‖f ((T^[n]) y)‖ ≤ 1 * A * F :=
        mul_le_mul (mul_le_mul (hB n hn) (haBound n hn) (norm_nonneg _) zero_le_one)
          (hfBound _) (norm_nonneg _) (mul_nonneg zero_le_one hA)
      _ = A * F := by rw [one_mul]
  apply Metric.tendsto_nhds.2
  intro ε hε
  obtain ⟨W₀, hW₀, hlog⟩ :=
    uniform_log_limit_of_prefix row 0 (A * F) (mul_nonneg hA hFnonneg) hrow hprefix
      (ε / 2) (half_pos hε)
  apply (eventually_logWindows (fun X W => dist (⨆ y : Y, ‖logAverage X W (row y)‖) 0 < ε)).2
  refine ⟨W₀, hW₀, fun X W hW hWX => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (Real.iSup_nonneg fun _ => norm_nonneg _)]
  apply lt_of_le_of_lt (ciSup_le fun y => ?_) (half_lt_self hε)
  simpa only [sub_zero] using (hlog X W hW hWX y).1.le

end OrdinaryV89
