import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.FiniteDioph
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.BinomialDigits
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Data.Nat.Choose.Bounds

namespace PC2D1.FND05
open Finset

private theorem digitSum (b : ℕ) (m : ℕ) (d : ℕ → ℕ)
    (hd : ∀ i, d i < b) (hz : ∀ i, m ≤ i → d i = 0) (k : ℕ) :
    d k = (∑ i ∈ range m, b ^ i * d i) / b ^ k % b := by
  induction m generalizing d k with
  | zero => simp [hz k (Nat.zero_le _)]
  | succ m ih =>
    have h : (∑ i ∈ range (m + 1), b ^ i * d i) =
        d 0 + b * (∑ i ∈ range m, b ^ i * d (i + 1)) := by
      rw [sum_range_succ', mul_sum, add_comm]
      simp only [pow_succ', mul_assoc, pow_zero, one_mul]
    rw [h]
    cases k with
    | zero => rw [pow_zero, Nat.div_one, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hd 0)]
    | succ k =>
      rw [pow_succ', ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (Nat.zero_le _ |>.trans_lt (hd 0)),
        Nat.div_eq_of_lt (hd 0), zero_add]
      exact ih (fun i => d (i + 1)) (fun i => hd _) (fun i hi => hz _ (by omega)) k

theorem chooseAbove (n k : ℕ) (h : n < k) : n.choose k = 0 := Nat.choose_eq_zero_of_lt h

theorem chooseDigit (n k : ℕ) :
    let b := 2 ^ (n + 1)
    n.choose k = (1 + b) ^ n / b ^ k % b := by
  intro b
  have hd (i : ℕ) : n.choose i < b :=
    (Nat.choose_le_two_pow n i).trans_lt (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self n))
  rw [add_comm 1 b, add_pow]
  simp only [one_pow, mul_one, Nat.cast_id]
  exact digitSum b (n+1) n.choose hd (fun i hi => chooseAbove n i hi) k

variable {α : Type} [Finite α] {f g : (α → ℕ) → ℕ}

theorem chooseGraph (hf : FiniteGraph f) (hg : FiniteGraph g) :
    FiniteGraph (fun x => (f x).choose (g x)) := by
  simp_rw [chooseDigit]
  have a := finiteGraph_iff.mp hf
  have b := Dioph.pow_dioph (Dioph.const_dioph 2) (Dioph.add_dioph a (Dioph.const_dioph 1))
  exact finiteGraph_iff.mpr (Dioph.mod_dioph (Dioph.div_dioph
    (Dioph.pow_dioph (Dioph.add_dioph (Dioph.const_dioph 1) b) a)
    (Dioph.pow_dioph b (finiteGraph_iff.mp hg))) b)

open scoped Classical
private theorem digitProduct (u v a : ℕ) (hu : u < 2 ^ a) :
    (∏ i ∈ range a, (v / 2 ^ i % 2).choose (u / 2 ^ i % 2)) =
      if BitIncluded u v then 1 else 0 := by
  classical
  split
  · rename_i h
    simp only [BitIncluded, Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq] at h
    apply prod_eq_one
    intro i _
    rcases Nat.mod_two_eq_zero_or_one (u / 2 ^ i) with h0 | h1
    · rw [h0, Nat.choose_zero_right]
    · rw [h i h1, h1, Nat.choose_self]
  · rename_i h
    simp only [BitIncluded, Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq] at h
    push Not at h
    obtain ⟨i, hi, hv⟩ := h
    have hia : i < a := by
      by_contra! he
      rw [Nat.div_eq_of_lt (hu.trans_le (Nat.pow_le_pow_right (by decide) he))] at hi
      contradiction
    apply prod_eq_zero (mem_range.mpr hia)
    rw [hi, (Nat.mod_two_eq_zero_or_one _).resolve_right hv]
    rfl

theorem bitIncluded_iff (u v : ℕ) : BitIncluded u v ↔ v.choose u % 2 = 1 := by
  classical
  let a := max u v
  have hu : u < 2 ^ a := (le_max_left u v).trans_lt Nat.lt_two_pow_self
  have hv : v < 2 ^ a := (le_max_right u v).trans_lt Nat.lt_two_pow_self
  have h := Choose.choose_modEq_prod_range_choose_nat hv hu
  unfold Nat.ModEq at h
  rw [h, digitProduct u v a hu]
  split <;> simp_all

theorem bitIncludedDioph (hf : FiniteGraph f) (hg : FiniteGraph g) :
    FiniteDioph {x | BitIncluded (f x) (g x)} := by
  simp_rw [bitIncluded_iff]
  exact finiteDioph_iff.mpr (Dioph.eq_dioph
    (Dioph.mod_dioph (finiteGraph_iff.mp (chooseGraph hg hf)) (Dioph.const_dioph 2))
    (Dioph.const_dioph 1))

end PC2D1.FND05
