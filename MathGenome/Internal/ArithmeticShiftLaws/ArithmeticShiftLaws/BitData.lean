import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.BitData
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.NormNum

open scoped BigOperators

namespace ArithmeticShiftLaws

noncomputable section

abbrev bitBase := BitDataSpec.bitBase
abbrev primeBand := BitDataSpec.primeBand
abbrev bitPrimeBand := BitDataSpec.bitPrimeBand
abbrev divisibilityBit := BitDataSpec.divisibilityBit
abbrev binaryRow := BitDataSpec.binaryRow

theorem mem_primeBand (lower upper : ℝ) (p : ℕ) :
    p ∈ primeBand lower upper ↔ p.Prime ∧ lower < (p : ℝ) ∧ (p : ℝ) ≤ upper := by
  simp only [primeBand, BitDataSpec.primeBand, Finset.mem_filter, Finset.mem_range,
    Nat.lt_succ_iff]
  constructor
  · rintro ⟨hfloor, hp, hlower⟩
    exact ⟨hp, hlower, (Nat.le_floor_iff' hp.ne_zero).mp hfloor⟩
  · rintro ⟨hp, hlower, hupper⟩
    exact ⟨Nat.le_floor hupper, hp, hlower⟩

theorem binaryRow_mem_Icc (N J n : ℕ) : binaryRow N J n ∈ Set.Icc (0 : ℝ) 1 := by
  have hbit (j : ℕ+) : 0 ≤ divisibilityBit N j n ∧ divisibilityBit N j n ≤ 1 := by
    unfold divisibilityBit BitDataSpec.divisibilityBit
    split <;> simp
  let q : ℝ := 1 / 2
  have hq : 0 ≤ q := by norm_num [q]
  change 0 ≤ (∑ i ∈ Finset.range J, q ^ (i + 1) *
    divisibilityBit N ⟨i + 1, i.succ_pos⟩ n) ∧
    (∑ i ∈ Finset.range J, q ^ (i + 1) * divisibilityBit N ⟨i + 1, i.succ_pos⟩ n) ≤ 1
  refine ⟨Finset.sum_nonneg (fun i _ => mul_nonneg (pow_nonneg hq _) (hbit _).1), ?_⟩
  calc
    _ ≤ ∑ i ∈ Finset.range J, q ^ (i + 1) :=
      Finset.sum_le_sum (fun i _ => mul_le_of_le_one_right (pow_nonneg hq _) (hbit _).2)
    _ = (∑ i ∈ Finset.range J, q ^ i) * q := by
      simp only [pow_succ, Finset.sum_mul]
    _ = 1 - q ^ J := by
      have h : 1 - q = q := by norm_num [q]
      simpa only [h] using geom_sum_mul_neg q J
    _ ≤ 1 := sub_le_self _ (pow_nonneg hq _)

end

end ArithmeticShiftLaws
