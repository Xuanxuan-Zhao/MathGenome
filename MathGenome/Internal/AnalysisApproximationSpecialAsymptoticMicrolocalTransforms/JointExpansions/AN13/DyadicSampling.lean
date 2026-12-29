import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.ScaleData
import Mathlib.Data.PNat.Interval
import Mathlib.Data.Nat.Log

open scoped ENNReal NNReal
open Finset
namespace JointExpansions.AN13
noncomputable section

private def block (j : ℕ) := Ico (2 ^ j : ℕ+) (2 ^ (j+1))

private lemma mem_block_iff (n : ℕ+) (j : ℕ) :
    n ∈ block j ↔ Nat.log 2 n.val = j := by
  rw [Nat.log_eq_iff (Or.inr ⟨by decide, n.pos.ne'⟩), block, mem_Ico]
  change ((2 ^ j : ℕ+).val ≤ n.val ∧ n.val < (2 ^ (j+1) : ℕ+).val) ↔ _
  simp

private lemma blocks (f : ℕ+ → ℝ≥0∞) :
    ∑' n, f n = ∑' j, ∑ n ∈ block j, f n := by
  calc
    _ = ∑' n, ∑' j : ℕ, if Nat.log 2 n.val = j then f n else 0 := by simp
    _ = _ := by
      rw [ENNReal.tsum_comm]
      apply tsum_congr
      intro j
      rw [tsum_eq_sum (s := block j) (by
        intro n hn
        exact ite_eq_right (mt (mem_block_iff n j).mpr hn))]
      exact sum_congr rfl fun n hn => ite_eq_left ((mem_block_iff n j).mp hn)

private lemma block_const (j : ℕ) (x : ℝ≥0∞) :
    ∑ _n ∈ block j, x / (2 ^ j : ℝ≥0∞) = x := by
  have hc : (block j).card = 2 ^ j := by
    rw [block, PNat.card_Ico]
    simp only [PNat.pow_coe, show (2 : ℕ+).val = 2 by rfl]
    rw [pow_succ]
    omega
  rw [sum_const, nsmul_eq_mul, hc, Nat.cast_pow, Nat.cast_ofNat]
  exact ENNReal.mul_div_cancel (by positivity) (by finiteness)

private def term (s : ℝ) (a : ℕ+ → ℝ≥0∞) (n : ℕ+) :=
  (n.val : ℝ≥0∞) ^ s * a n

private lemma term_cmp {s : ℝ} (hs : 0 < s) {a : ℕ+ → ℝ≥0∞} (ha : Antitone a)
    {n m : ℕ+} (h : m ≤ n) (h' : n ≤ 2 * m) :
    term s a n ≤ 2 ^ s * term s a m := by
  have hc : (n.val : ℝ≥0∞) ≤ 2 * m.val := by
    exact_mod_cast (show n.val ≤ 2 * m.val from h')
  unfold term
  rw [← mul_assoc, ← ENNReal.mul_rpow_of_nonneg _ _ hs.le]
  exact mul_le_mul' (ENNReal.rpow_le_rpow hc hs.le) (ha h)

private lemma upper {s : ℝ} (hs : 0 < s) {a : ℕ+ → ℝ≥0∞} (ha : Antitone a)
    {j : ℕ} {n : ℕ+} (hn : n ∈ block j) :
    term s a n ≤ 2 ^ s * term s a (2 ^ j) := by
  obtain ⟨hl, hu⟩ := mem_Ico.mp hn
  exact term_cmp hs ha hl (by rw [← pow_succ']; exact hu.le)

private lemma power_bounds {s p : ℝ} (hs : 0 < s) (hp : 0 ≤ p)
    {a : ℕ+ → ℝ≥0∞} (ha : Antitone a) :
    let W := fun n : ℕ+ => term s a n ^ p / (n.val : ℝ≥0∞)
    let B := fun j : ℕ => term s a (2 ^ j) ^ p
    let K := ((2 : ℝ≥0∞) ^ s) ^ p
    (∑' n, W n) ≤ K * ∑' j, B j ∧
    (∑' j, B j) ≤ (1 + 2 * K) * ∑' n, W n := by
  intro W B K
  constructor
  · rw [blocks W, ← ENNReal.tsum_mul_left]
    apply ENNReal.tsum_le_tsum
    intro j
    refine le_trans ?_ (block_const j (K * B j)).le
    apply sum_le_sum
    intro n hn
    apply ENNReal.div_le_div
    · simpa only [ENNReal.mul_rpow_of_nonneg _ _ hp, K, B] using
        ENNReal.rpow_le_rpow (upper hs ha hn) hp
    · have h : (2 ^ j : ℕ+).val ≤ n.val := (mem_Ico.mp hn).1
      simpa using (Nat.cast_le.mpr h : ((2 ^ j : ℕ+).val : ℝ≥0∞) ≤ n.val)
  · rw [tsum_eq_zero_add' ENNReal.summable, add_mul, one_mul]
    apply add_le_add
    · simpa [W, B] using (ENNReal.le_tsum (f := W) 1)
    · rw [blocks W, ← ENNReal.tsum_mul_left]
      apply ENNReal.tsum_le_tsum
      intro j
      refine le_trans (block_const j (B (j+1))).symm.le ?_
      rw [Finset.mul_sum]
      apply sum_le_sum
      intro n hn
      obtain ⟨hl, hu⟩ := mem_Ico.mp hn
      have h := term_cmp hs ha hu.le (by rw [pow_succ']; exact mul_le_mul_right hl _)
      have hn' : n.val ≤ (2 ^ (j+1) : ℕ+).val := hu.le
      have hc : (n.val : ℝ≥0∞) ≤ 2 * 2 ^ j := by
        simpa [pow_succ'] using (Nat.cast_le.mpr hn' :
          (n.val : ℝ≥0∞) ≤ (2 ^ (j+1) : ℕ+).val)
      dsimp only [W]
      rw [← mul_div_assoc, ← ENNReal.mul_div_mul_left (B (j+1)) (2 ^ j)
        (show (2 : ℝ≥0∞) ≠ 0 by norm_num) (by finiteness), mul_assoc]
      apply ENNReal.div_le_div _ hc
      apply mul_le_mul_right
      simpa only [ENNReal.mul_rpow_of_nonneg _ _ hp, K, B] using ENNReal.rpow_le_rpow h hp

private lemma compare {X : Type} {F G : X → ℝ≥0∞} (C D : ℝ≥0∞)
    (hc : 0 < C) (hc' : C ≠ ⊤) (hd : 0 < D) (hd' : D ≠ ⊤)
    (h : ∀ a, F a ≤ C * G a ∧ G a ≤ D * F a) :
    scaleEquivalent F G := by
  refine ⟨C.toNNReal, D.toNNReal, ENNReal.toNNReal_pos hc.ne' hc',
    ENNReal.toNNReal_pos hd.ne' hd', ?_⟩
  rwa [ENNReal.coe_toNNReal hc', ENNReal.coe_toNNReal hd']

/-- Dyadic sampling with constants uniform over all decreasing sequences. -/
theorem dyadicSampling (s : ℝ) (hs : 0 < s) (q : ScaleExponent) :
    scaleEquivalent
      (fun a : {a : ℕ+ → ℝ≥0∞ // Antitone a} =>
        weightedEllQ q fun n => (n.val : ℝ≥0∞) ^ s * a.val n)
      (fun a => ellQ q fun j : ℕ =>
        ((2 : ℝ≥0∞) ^ j) ^ s * a.val (2 ^ j)) := by
  have he (a : ℕ+ → ℝ≥0∞) (j : ℕ) :
      ((2 : ℝ≥0∞) ^ j) ^ s * a (2 ^ j) = term s a (2 ^ j) := by
    simp [term]
  have h2 : 0 < (2 : ℝ≥0∞) ^ s := ENNReal.rpow_pos (by norm_num) (by finiteness)
  have h2' : (2 : ℝ≥0∞) ^ s ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg hs.le (by finiteness)
  by_cases hq : q.val = ⊤
  · refine compare (2 ^ s) 1 h2 h2' one_pos (by finiteness) ?_
    intro a
    simp only [weightedEllQ_of_top hq, ellQ_of_top hq, he, one_mul]
    constructor
    · apply iSup_le
      intro n
      exact (upper hs a.property ((mem_block_iff n _).mpr rfl)).trans
        (mul_le_mul_right (le_iSup (fun j : ℕ => term s a.val (2 ^ j)) _) _)
    · exact iSup_le fun j => le_iSup (term s a.val) (2 ^ j)
  · let p := q.val.toReal
    have hp : 0 ≤ p := ENNReal.toReal_nonneg
    have hi : 0 ≤ p⁻¹ := inv_nonneg.mpr hp
    let K := ((2 : ℝ≥0∞) ^ s) ^ p
    have hk : 0 < K := ENNReal.rpow_pos h2 h2'
    have hk' : K ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hp h2'
    have hd : 1 + 2 * K ≠ ⊤ := by finiteness
    refine compare (K ^ p⁻¹) ((1 + 2 * K) ^ p⁻¹)
      (ENNReal.rpow_pos hk hk') (ENNReal.rpow_ne_top_of_nonneg hi hk')
      (ENNReal.rpow_pos (by positivity) hd) (ENNReal.rpow_ne_top_of_nonneg hi hd) ?_
    intro a
    simp only [weightedEllQ, ellQ, ScaleDataSpec.weightedEllQ, ScaleDataSpec.ellQ,
      hq, ↓reduceIte, he]
    obtain ⟨hw, hb⟩ := power_bounds hs hp a.property
    constructor
    · rw [← ENNReal.mul_rpow_of_nonneg _ _ hi]
      exact ENNReal.rpow_le_rpow hw hi
    · rw [← ENNReal.mul_rpow_of_nonneg _ _ hi]
      exact ENNReal.rpow_le_rpow hb hi

end
end JointExpansions.AN13
