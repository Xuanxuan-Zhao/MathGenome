import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Base
import Mathlib.NumberTheory.PrimeCounting

open scoped BigOperators
open LocalUniformity (primesUpTo)

namespace ArithmeticShiftLaws.PrimeEstimatesSpec

/-- Chebyshev's upper bound for the sum of natural logarithms of primes. -/
def chebyshevStatement : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 3 ≤ x →
    (∑ p ∈ primesUpTo x, Real.log (p : ℝ)) ≤ C * x

def primeCountingStatement : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 3 ≤ x →
    (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤ C * (x / Real.log x)

def weightedMertensStatement : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 3 ≤ x →
    |(∑ p ∈ primesUpTo x, Real.log (p : ℝ) / (p : ℝ)) - Real.log x| ≤ C

def reciprocalMertensStatement : Prop :=
  ∃ B C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 3 ≤ x →
    |(∑ p ∈ primesUpTo x, 1 / (p : ℝ)) - Real.log (Real.log x) - B| ≤ C / Real.log x

def primeProductStatement : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ x : ℝ, 3 ≤ x →
    let product := ∏ p ∈ primesUpTo x, (1 - 1 / (p : ℝ))⁻¹
    c * Real.log x ≤ product ∧ product ≤ C * Real.log x

/-- Subtraction at both cutoffs gives an estimate over the interval `(x, y]`. -/
def weightedIntervalStatement : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ x y : ℝ, 3 ≤ x → x ≤ y →
    |(∑ p ∈ primesUpTo y \ primesUpTo x, Real.log (p : ℝ) / (p : ℝ)) -
      Real.log (y / x)| ≤ C

/-- The constant in the reciprocal Mertens formula cancels on `(x, y]`. -/
def reciprocalIntervalStatement : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ x y : ℝ, 3 ≤ x → x ≤ y →
    |(∑ p ∈ primesUpTo y \ primesUpTo x, 1 / (p : ℝ)) -
      Real.log (Real.log y / Real.log x)| ≤ C / Real.log x

end ArithmeticShiftLaws.PrimeEstimatesSpec
