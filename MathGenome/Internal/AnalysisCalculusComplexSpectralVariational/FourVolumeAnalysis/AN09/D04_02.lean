import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.D04_02
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.ProductPrefixes
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.LogMajorization
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Basic.ENNReal.BigOperators

namespace FourVolumeAnalysis.AN09
open Finset

private theorem powerPrefix (x y : ℕ → ℝ) (hx : Antitone x) (hy : Antitone y)
    (nx : ∀ i, 0 ≤ x i) (ny : ∀ i, 0 ≤ y i)
    (hp : ∀ k : ℕ, 1 ≤ k → ∏ i ∈ range k, x i ≤ ∏ i ∈ range k, y i)
    (r : ℝ) (hr : 0 < r) (n : ℕ) :
    ∑ i ∈ range n, x i ^ r ≤ ∑ i ∈ range n, y i ^ r := by
  induction n with
  | zero => simp
  | succ n ih =>
    by_cases hn : 0 < x n
    · have px : ∀ i < n + 1, 0 < x i :=
        fun i hi => hn.trans_le (hx (Nat.le_of_lt_succ hi))
      have pos : 0 < ∏ i ∈ range (n + 1), y i :=
        (prod_pos (fun i hi => px i (mem_range.mp hi))).trans_le (hp _ (Nat.succ_pos n))
      have py : ∀ i < n + 1, 0 < y i := by
        intro i hi
        exact lt_of_le_of_ne (ny i) fun h =>
          pos.ne' (prod_eq_zero (mem_range.mpr hi) h.symm)
      refine logMajorization (n + 1) x y (hx.antitoneOn _) (hy.antitoneOn _) px py ?_ r hr
      intro k _
      cases k with
      | zero => simp
      | succ k => exact hp _ (Nat.succ_pos k)
    · rw [sum_range_succ, sum_range_succ, le_antisymm (le_of_not_gt hn) (nx n),
        Real.zero_rpow hr.ne']
      exact add_le_add ih (Real.rpow_nonneg (ny n) r)

theorem productSingularValues : Specs.productSingularValues := by
  intro H K L _ _ _ _ _ _ _ _ _ A B ha hb
  have hp := productPrefixes A B ha hb
  refine ⟨hp, ?_⟩
  intro r hr
  obtain ⟨na, ma, _⟩ := singularSeq_properties A ha
  obtain ⟨nb, mb, _⟩ := singularSeq_properties B hb
  obtain ⟨nx, mx, _⟩ := singularSeq_properties (A.comp B) (ha.comp_clm B)
  let y := fun i => Specs.singularSeqValue A i * Specs.singularSeqValue B i
  have ny : ∀ i, 0 ≤ y i := fun i => mul_nonneg (na i) (nb i)
  have my : Antitone y := fun i j h => mul_le_mul (ma h) (mb h) (nb j) (na i)
  unfold Specs.singularPowerSumValue
  rw [ENNReal.tsum_eq_iSup_nat, ENNReal.tsum_eq_iSup_nat]
  refine iSup_mono fun n => ?_
  have h := ENNReal.ofReal_le_ofReal (powerPrefix _ y mx my nx ny hp r hr n)
  rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => Real.rpow_nonneg (nx i) r),
    ENNReal.ofReal_sum_of_nonneg (fun i _ => Real.rpow_nonneg (ny i) r)] at h
  exact h

end FourVolumeAnalysis.AN09
