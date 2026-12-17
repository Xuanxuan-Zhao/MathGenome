import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Shift
import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Arithmetic.RotationTail

open Finset MeasureTheory
open ShiftLimits.ValuationCostSpec (average)
open ShiftLimits.RotationTailData (divides)

namespace ComplexShiftLimits.DivisorVarianceSpec

/-- The finite average is expectation with respect to the shared law of the sample. -/
def average_eq_integralStatement : Prop :=
  ∀ (N : ShiftSpec.Positive) (f : ℕ → ℝ),
    average (N : ℕ) f = ∫ n, f n ∂(ShiftSpec.uniformPrefix N : Measure ℕ)

/-- The bound holds on any finite prime set, including any band of primes
at most the fourth root of the cutoff. -/
def centeredSecondMomentStatement : Prop :=
  ∀ (N : ℕ) (S : Finset ℕ) (a : ℕ → ℝ),
    0 < N → (∀ p ∈ S, p.Prime) →
    average N (fun n => (∑ p ∈ S, a p * (divides p n - 1 / (p : ℝ))) ^ 2) ≤
      (∑ p ∈ S, a p ^ 2 / (p : ℝ)) + 3 * (∑ p ∈ S, |a p|) ^ 2 / (N : ℝ)

/-- The cost of keeping just one occurrence of each prime. -/
def repeatedPrimeErrorStatement : Prop :=
  ∀ (N : ℕ) (S : Finset ℕ) (a : ℕ → ℝ),
    0 < N → (∀ p ∈ S, p.Prime) →
    average N (fun n => |∑ p ∈ S, a p * ((n.factorization p : ℝ) - divides p n)|) ≤
      ∑ p ∈ S, |a p| / ((p : ℝ) * ((p : ℝ) - 1))

/-- The total cost of deleting repeated factors and changing the centers from
one over p minus one to one over p. -/
def centeredPrimeErrorStatement : Prop :=
  ∀ (N : ℕ) (S : Finset ℕ) (a : ℕ → ℝ),
    0 < N → (∀ p ∈ S, p.Prime) →
    average N (fun n =>
      |(∑ p ∈ S, a p * ((n.factorization p : ℝ) - 1 / ((p : ℝ) - 1))) -
        (∑ p ∈ S, a p * (divides p n - 1 / (p : ℝ)))|) ≤
      2 * ∑ p ∈ S, |a p| / ((p : ℝ) * ((p : ℝ) - 1))

/-- Uncentered second moment above the fourth root of the cutoff.
The natural fourth-power inequality gives the exact strict cutoff. -/
def largePrimeSecondMomentStatement : Prop :=
  ∀ (N : ℕ) (S : Finset ℕ) (a : ℕ → ℝ),
    0 < N → (∀ p ∈ S, p.Prime ∧ N < p ^ 4) →
    average N (fun n => (∑ p ∈ S, a p * divides p n) ^ 2) ≤
      4 * ∑ p ∈ S, a p ^ 2 / (p : ℝ)

end ComplexShiftLimits.DivisorVarianceSpec
