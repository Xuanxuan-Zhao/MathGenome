import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN01.LittlewoodData
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN01.Series
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Tactic.Linarith

open SingleVariableAnalysis
namespace FourVolumes.AN01.Littlewood

private theorem corrected_le (x M d p q : ℝ) (hd : 0 < d)
    (hx : -M ≤ d * x) (hpq : p ≤ q) :
    x * p - M * ((q - p) / d) ≤ x * q := by
  have h : -(M / d) ≤ x := by
    rw [← neg_div, div_le_iff₀ hd, mul_comm x]
    exact hx
  have h' := mul_le_mul_of_nonneg_right h (sub_nonneg.mpr hpq)
  rw [neg_mul, div_mul_eq_mul_div, mul_div_assoc] at h'
  linarith only [h']

theorem oneSidedSqueeze (a : ℕ → ℝ) (M : ℝ) (_hM : 0 ≤ M)
    (ha : ∀ n : ℕ, 1 ≤ n → -M ≤ (n : ℝ) * a n)
    (L U : Polynomial ℝ)
    (hL : ∀ x ∈ Set.Icc (0 : ℝ) 1, L.eval x ≤ H x)
    (hU : ∀ x ∈ Set.Icc (0 : ℝ) 1, H x ≤ U.eval x)
    (hL1 : L.eval 1 = 1) (hU1 : U.eval 1 = 1)
    (N : {N : ℕ // 0 < N})
    (qL : Summable (weightedTerm a L N)) (qU : Summable (weightedTerm a U N))
    (eL : Summable (errorTerm L N)) (eU : Summable (errorTerm U N)) :
    Q a L N qL - M * E L N eL ≤ realPartialSum a N.val ∧
    realPartialSum a N.val ≤ Q a U N qU + M * E U N eU := by
  let c := fun n => a n * H (t n N)
  have hc : HasSum c (realPartialSum a N.val) := by
    have heq : realPartialSum a N.val = ∑ n ∈ Finset.range (N.val + 1), c n := by
      rw [realPartialSum_eq]
      refine Finset.sum_congr rfl fun n hn => ?_
      simp [c, H_t, Nat.le_of_lt_succ (Finset.mem_range.mp hn)]
    rw [heq]
    apply hasSum_sum_of_ne_finset_zero
    intro n hn
    have hn' : ¬ n ≤ N.val := fun h => hn (Finset.mem_range.mpr (Nat.lt_succ_of_le h))
    simp [c, H_t, hn']
  let err := fun (P : Polynomial ℝ) (n : ℕ) => |P.eval (t n N) - H (t n N)| / (n : ℝ)
  have herr (P : Polynomial ℝ) (e : Summable (errorTerm P N)) :
      HasSum (err P) (E P N e) := by
    rw [← hasSum_nat_add_iff' 1, Finset.sum_range_one, show err P 0 = 0 by simp [err],
      sub_zero]
    exact e.hasSum
  have ht (n : ℕ) : t n N ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg n))
        (Nat.cast_nonneg _))⟩
  have ht0 : t 0 N = 1 := by simp [t, Specs.FourVolumes.AN01.Littlewood.t]
  have hH1 : H 1 = 1 := by simpa [ht0] using (H_t 0 N)
  constructor
  · refine hasSum_le ?_ (qL.hasSum.sub ((herr L eL).mul_left M)) hc
    intro n
    change a n * L.eval (t n N) - M * err L n ≤ a n * H (t n N)
    cases n with
    | zero => simp [err, ht0, hL1, hH1]
    | succ k =>
      have hp := hL _ (ht (k + 1))
      dsimp only [err]
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hp)]
      exact corrected_le _ _ _ _ _ (Nat.cast_pos.mpr (Nat.succ_pos k)) (ha _ (Nat.succ_pos k)) hp
  · refine hasSum_le ?_ hc (qU.hasSum.add ((herr U eU).mul_left M))
    intro n
    change a n * H (t n N) ≤ a n * U.eval (t n N) + M * err U n
    cases n with
    | zero => simp [err, ht0, hU1, hH1]
    | succ k =>
      have hp := hU _ (ht (k + 1))
      dsimp only [err]
      rw [abs_of_nonneg (sub_nonneg.mpr hp), ← sub_le_iff_le_add]
      exact corrected_le _ _ _ _ _ (Nat.cast_pos.mpr (Nat.succ_pos k)) (ha _ (Nat.succ_pos k)) hp

end FourVolumes.AN01.Littlewood
