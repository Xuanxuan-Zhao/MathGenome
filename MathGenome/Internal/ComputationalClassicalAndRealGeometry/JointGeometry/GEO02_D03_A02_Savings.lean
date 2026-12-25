import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D03_A02_Residual
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_D03_A02_Savings
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace JointGeometry.Savings

open scoped BigOperators
open JointGeometry.Residual (a b a_zero b_zero a_succ b_succ)

private def weight (r : ℕ) : ℕ := (3 ^ r + 1) / 2

private def weightedSum (ks w : ℕ → ℕ) (i : ℕ) : ℕ :=
  ∑ j ∈ Finset.range i, ks (j + 1) * w (i - (j + 1))

private theorem weightedSum_succ (ks w : ℕ → ℕ) (i : ℕ) :
    weightedSum ks w (i + 1) =
      weightedSum ks (fun r => w (r + 1)) i + ks (i + 1) * w 0 := by
  unfold weightedSum
  rw [Finset.sum_range_succ, Nat.sub_self]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  have hj' := Finset.mem_range.mp hj
  rw [show i + 1 - (j + 1) = i - (j + 1) + 1 by omega]

private theorem weight_succ (r : ℕ) : weight (r + 1) = weight r + 3 ^ r := by
  unfold weight
  rw [pow_succ]
  omega

private theorem b_formula (ks : ℕ → ℕ) (i : ℕ) :
    b ks i = weightedSum ks (fun r => 3 ^ r) i := by
  induction i with
  | zero => simp [weightedSum]
  | succ i ih =>
    rw [b_succ, ih, weightedSum_succ]
    simp only [weightedSum, pow_zero, mul_one, Finset.mul_sum, pow_succ]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    ring

private theorem a_formula (ks : ℕ → ℕ) (i : ℕ) :
    a ks i = weightedSum ks weight i := by
  induction i with
  | zero => simp [weightedSum]
  | succ i ih =>
    rw [a_succ, ih, b_formula, weightedSum_succ]
    simp only [weightedSum, weight_succ, Nat.mul_add, Finset.sum_add_distrib]
    have hweight : weight 0 = 1 := rfl
    rw [hweight, mul_one]
    ac_rfl

theorem exponentFormula : Specs.JointGeometry.Savings.ExponentFormula := by
  intro ks i
  exact (a_formula ks i).le

private theorem degree_accounting (ks m : ℕ → ℕ) (d i : ℕ) (h₀ : m 0 = 1)
    (hstep : ∀ j < i, m (j + 1) + ks (j + 1) = d * m j) :
    m i + weightedSum ks (fun r => d ^ r) i = d ^ i := by
  induction i with
  | zero => simp [weightedSum, h₀]
  | succ i ih =>
    have hprev := ih (fun j hj => hstep j (Nat.lt_succ_of_lt hj))
    have hlast := hstep i (Nat.lt_succ_self i)
    have hsum :
        weightedSum ks (fun r => d ^ (r + 1)) i =
          d * weightedSum ks (fun r => d ^ r) i := by
      simp only [weightedSum, Finset.mul_sum, pow_succ]
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [weightedSum_succ, pow_zero, mul_one, hsum]
    calc
      _ = (m (i + 1) + ks (i + 1)) + d * weightedSum ks (fun r => d ^ r) i := by
        ac_rfl
      _ = d ^ (i + 1) := by
        rw [hlast, ← Nat.mul_add, hprev, pow_succ, Nat.mul_comm]

theorem degreeFormula : Specs.JointGeometry.Savings.DegreeFormula := by
  intro ks m d i h₀ hstep
  change m i = d ^ i - weightedSum ks (fun r => d ^ r) i
  have h := degree_accounting ks m d i h₀ hstep
  omega

private theorem weight_le_pow {d : ℕ} (hd : 3 ≤ d) (r : ℕ) : weight r ≤ d ^ r := by
  have hp : 3 ^ r ≤ d ^ r := Nat.pow_le_pow_left hd r
  have hpos : 0 < (3 : ℕ) ^ r := Nat.pow_pos (by decide)
  unfold weight
  omega

theorem exponentBudget : Specs.JointGeometry.Savings.ExponentBudget := by
  intro ks m d i hd h₀ hstep
  have hsum : weightedSum ks weight i ≤ weightedSum ks (fun r => d ^ r) i :=
    Finset.sum_le_sum fun j _ => Nat.mul_le_mul_left _ (weight_le_pow hd _)
  have hdegree := degree_accounting ks m d i h₀ hstep
  change a ks i + m i ≤ d ^ i
  rw [a_formula]
  omega

private theorem weight_add_le_pow {d : ℕ} (hd : 3 ≤ d) {r : ℕ} (hr : 2 ≤ r) :
    weight r + (d - 1) ≤ d ^ r := by
  obtain ⟨s, rfl⟩ : ∃ s : ℕ, r = s + 2 := ⟨r - 2, by omega⟩
  induction s with
  | zero =>
    change 5 + (d - 1) ≤ d ^ 2
    have h := Nat.mul_le_mul_left d hd
    rw [pow_two]
    omega
  | succ s ih =>
    have hidx : s + 1 + 2 = s + 2 + 1 := by omega
    rw [hidx, weight_succ, pow_succ d (s + 2)]
    have hp : 3 ^ (s + 2) ≤ d ^ (s + 2) := Nat.pow_le_pow_left hd _
    have hdouble := Nat.mul_le_mul_left (d ^ (s + 2)) (show 2 ≤ d by omega)
    rw [Nat.mul_two] at hdouble
    omega

private def gap (d r : ℕ) : ℕ := d ^ r - weight r

private theorem exists_gap_term (ks : ℕ → ℕ) (d n : ℕ) (hd : 3 ≤ d) (hn : 2 ≤ n)
    (hearlier : ∃ j, 1 ≤ j ∧ j < n ∧ 0 < ks j)
    (hregular : ¬ ((∀ j, 1 ≤ j → j < n - 1 → ks j = 0) ∧ ks (n - 1) = 1)) :
    ∃ j ∈ Finset.range n, d - 1 ≤ ks (j + 1) * gap d (n - (j + 1)) := by
  by_cases hearly : ∃ j, 1 ≤ j ∧ j < n - 1 ∧ 0 < ks j
  · obtain ⟨j, hj₁, hj₂, hk⟩ := hearly
    refine ⟨j - 1, Finset.mem_range.mpr (by omega), ?_⟩
    rw [show j - 1 + 1 = j by omega]
    have hgap := weight_add_le_pow hd (show 2 ≤ n - j by omega)
    have hmul : 1 * gap d (n - j) ≤ ks j * gap d (n - j) :=
      Nat.mul_le_mul_right _ hk
    rw [one_mul] at hmul
    unfold gap at hmul
    unfold gap
    omega
  · have hzero : ∀ j, 1 ≤ j → j < n - 1 → ks j = 0 := by
      intro j hj₁ hj₂
      by_contra hj
      exact hearly ⟨j, hj₁, hj₂, Nat.pos_of_ne_zero hj⟩
    obtain ⟨j, hj₁, hj₂, hk⟩ := hearlier
    have hj : j = n - 1 := by
      by_contra hne
      exact (Nat.ne_of_gt hk) (hzero j hj₁ (by omega))
    have htwo : 2 ≤ ks (n - 1) := by
      rw [hj] at hk
      have hne : ks (n - 1) ≠ 1 := fun heq => hregular ⟨hzero, heq⟩
      omega
    refine ⟨n - 2, Finset.mem_range.mpr (by omega), ?_⟩
    rw [show n - 2 + 1 = n - 1 by omega, show n - (n - 1) = 1 by omega]
    change d - 1 ≤ ks (n - 1) * (d ^ 1 - 2)
    rw [pow_one]
    have hmul := Nat.mul_le_mul_right (d - 2) htwo
    rw [Nat.two_mul] at hmul
    omega

theorem lastStepBudget : Specs.JointGeometry.Savings.LastStepBudget := by
  intro ks m d n hd hn h₀ hstep hearlier hregular
  have hsplit :
      weightedSum ks (fun r => d ^ r) n =
        weightedSum ks weight n + weightedSum ks (gap d) n := by
    simp only [weightedSum, ← Finset.sum_add_distrib, ← Nat.mul_add]
    apply Finset.sum_congr rfl
    intro j _
    rw [gap, Nat.add_sub_of_le (weight_le_pow hd _)]
  obtain ⟨j, hj, hterm⟩ := exists_gap_term ks d n hd hn hearlier hregular
  have hsum : d - 1 ≤ weightedSum ks (gap d) n := by
    unfold weightedSum
    exact hterm.trans (Finset.single_le_sum
      (f := fun q => ks (q + 1) * gap d (n - (q + 1))) (fun _ _ => Nat.zero_le _) hj)
  have hdegree := degree_accounting ks m d n h₀ hstep
  change a ks n + m n + (d - 1) ≤ d ^ n
  rw [a_formula]
  omega

end JointGeometry.Savings
