import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Shift

open Filter MeasureTheory
open scoped Topology

namespace ComplexShiftLimits.ConcentrationFrequenciesSpec

/-- The completely additive function with prime increments (a_p). -/
noncomputable def additiveValue (a : ℕ → ℝ) (n : ℕ) : ℝ :=
  n.factorization.sum (fun p k ↦ (k : ℝ) * a p)

/-- The squared prime-distance summand for the additive phase and a real twist. -/
noncomputable def primeError (a : ℕ → ℝ) (s t : ℝ) (p : Nat.Primes) : ℝ :=
  ‖(Circle.exp (s * a p) : ℂ) - (ShiftSpec.twist t p : ℂ)‖ ^ 2 / ((p : ℕ) : ℝ)

/-- Concentration at arbitrarily large positive cutoffs yields a bounded set of
frequencies of positive Lebesgue measure, with a twist bound uniform in the
prime increments and the radius. -/
def concentrationFrequenciesStatement : Prop :=
  ∀ δ : ℝ, 0 < δ →
    ∃ C : ℝ, ∀ (a : ℕ → ℝ) (R : ℝ), 0 < R →
      (∀ M : ℕ, ∃ N : ShiftSpec.Positive, M ≤ (N : ℕ) ∧
        ENNReal.ofReal δ ≤
          (ShiftSpec.uniformPrefix N : Measure ℕ) {n | |additiveValue a n| ≤ R}) →
      ∃ E : Set ℝ, Bornology.IsBounded E ∧ MeasurableSet E ∧ 0 < volume E ∧
        ∀ s ∈ E, ∃ t : ℝ, |t| ≤ C ∧
          Summable (primeError a s t) ∧ ∑' p, primeError a s t p ≤ C

end ComplexShiftLimits.ConcentrationFrequenciesSpec
