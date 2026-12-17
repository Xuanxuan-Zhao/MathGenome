import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.Core
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.Floor.Semiring

open scoped BigOperators

namespace ArithmeticShiftLaws.BitDataSpec

noncomputable section

/-- The base of the moving prime bands in Sections 13 and 20. -/
def bitBase (N : ℕ) : ℝ :=
  max 3 (Real.log (N : ℝ))

/-- The primes in the real interval `(lower, upper]`. -/
def primeBand (lower upper : ℝ) : Finset ℕ :=
  (Finset.range (⌊upper⌋₊ + 1)).filter (fun p => p.Prime ∧ lower < (p : ℝ))

/-- The `j`th band, with the first band given by `j = 1`. -/
def bitPrimeBand (N : ℕ) (j : ℕ+) : Finset ℕ :=
  primeBand (bitBase N ^ (2 ^ ((j : ℕ) - 1) : ℕ)) (bitBase N ^ (2 ^ (j : ℕ) : ℕ))

/-- The avoidance indicator for one prime band. -/
def divisibilityBit (N : ℕ) (j : ℕ+) (n : ℕ) : ℝ := by
  classical
  exact if CoreSpec.Avoids n (bitPrimeBand N j) then 1 else 0

/-- The deterministic row at cutoff `N` with `J` binary digits.
Along the paper's cutoff sequences the digit counts are positive and tend to infinity. -/
def binaryRow (N J : ℕ) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range J, (1 / 2 : ℝ) ^ (i + 1) * divisibilityBit N ⟨i + 1, i.succ_pos⟩ n

def mem_primeBandStatement : Prop :=
  ∀ (lower upper : ℝ) (p : ℕ),
    p ∈ primeBand lower upper ↔ p.Prime ∧ lower < (p : ℝ) ∧ (p : ℝ) ≤ upper

def binaryRow_mem_IccStatement : Prop :=
  ∀ N J n : ℕ, binaryRow N J n ∈ Set.Icc (0 : ℝ) 1

abbrev bitBaseType := type_of% @bitBase
abbrev primeBandType := type_of% @primeBand
abbrev bitPrimeBandType := type_of% @bitPrimeBand
abbrev divisibilityBitType := type_of% @divisibilityBit
abbrev binaryRowType := type_of% @binaryRow

end

end ArithmeticShiftLaws.BitDataSpec
