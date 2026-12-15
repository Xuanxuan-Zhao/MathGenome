import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ApWordPeriod
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ApGroupOrders

namespace OrdinaryV89.ApWordPeriod

open Finset

private theorem dvd_descFactorial_succ (N i : ℕ) : N ∣ N.descFactorial (i + 1) := by
  induction i with
  | zero => simp
  | succ i ih =>
      rw [Nat.descFactorial_succ]
      exact Nat.dvd_mul_left_of_dvd ih _

theorem cardDvdChoose : Specs.ApWordPeriod.cardDvdChoose := by
  intro G _ _ k j hj hjk
  let N := k.factorial * Nat.card G
  change Nat.card G ∣ N.choose j
  apply Nat.dvd_of_mul_dvd_mul_left (Nat.factorial_pos j)
  rw [← Nat.descFactorial_eq_factorial_mul_choose]
  refine (Nat.mul_dvd_mul_right (Nat.factorial_dvd_factorial hjk) _).trans ?_
  change N ∣ N.descFactorial j
  rw [← Nat.succ_pred_eq_of_pos hj]
  exact dvd_descFactorial_succ _ _

theorem chooseNeg : Specs.ApWordPeriod.chooseNeg := by
  intro a j ha
  have hcast : ((a + j - 1 : ℕ) : ℤ) = (a : ℤ) + j - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ a + j), Nat.cast_add, Nat.cast_one]
  rw [Ring.choose_neg, ← hcast, Ring.choose_natCast]
  change ((Int.negOnePow j : ℤ) * _) = _
  rw [Int.coe_negOnePow_natCast]

theorem chooseModEq : Specs.ApWordPeriod.chooseModEq := by
  intro G _ _ k j n _ hjk
  let P : ℤ := ↑(k.factorial * Nat.card G)
  change Ring.choose (P + n) j ≡ Ring.choose n j [ZMOD (Nat.card G : ℤ)]
  let s := antidiagonal j
  let f : ℕ × ℕ → ℤ := fun ij => Ring.choose P ij.1 * Ring.choose n ij.2
  have hmem : (0, j) ∈ s := by simp [s, Finset.mem_antidiagonal]
  have hsum : Ring.choose (P + n) j = (∑ ij ∈ s.erase (0, j), f ij) + Ring.choose n j := by
    rw [Ring.add_choose_eq j (Commute.all P n)]
    change (∑ ij ∈ s, f ij) = _
    rw [← s.sum_erase_add f hmem]
    simp [f]
  apply Int.ModEq.symm
  apply Int.modEq_iff_dvd.mpr
  rw [hsum, add_sub_cancel_right]
  apply Finset.dvd_sum
  intro ij hij
  obtain ⟨hnt, hin⟩ := mem_erase.mp hij
  have htotal : ij.1 + ij.2 = j := Finset.mem_antidiagonal.mp hin
  have hpos : 0 < ij.1 := by
    by_contra! h
    apply hnt
    exact Prod.ext (by omega) (by omega)
  have hd : Nat.card G ∣ (k.factorial * Nat.card G).choose ij.1 :=
    cardDvdChoose (G := G) k ij.1 hpos (by omega)
  change (Nat.card G : ℤ) ∣
    Ring.choose (↑(k.factorial * Nat.card G) : ℤ) ij.1 * Ring.choose n ij.2
  rw [Ring.choose_natCast]
  exact dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr hd) _

theorem wordPeriodic : Specs.ApWordPeriod.wordPeriodic := by
  intro G _ _ k c n
  change (List.ofFn fun j => c j ^ Ring.choose (n + ↑(k.factorial * Nat.card G)) j.val).prod =
    (List.ofFn fun j => c j ^ Ring.choose n j.val).prod
  congr 1
  apply congrArg List.ofFn
  funext j
  have hshift : Ring.choose (n + ↑(k.factorial * Nat.card G)) j.val ≡
      Ring.choose n j.val [ZMOD (Nat.card G : ℤ)] := by
    by_cases hj : j.val = 0
    · simp [hj]
    · rw [add_comm n]
      exact chooseModEq (G := G) k j.val n (Nat.pos_of_ne_zero hj) (Nat.le_of_lt_succ j.isLt)
  exact (zpow_eq_zpow_iff_modEq (x := c j)).mpr
    (hshift.of_dvd (Int.natCast_dvd_natCast.mpr (ApGroupOrders.orderOfDvdCard (c j))))

end OrdinaryV89.ApWordPeriod
