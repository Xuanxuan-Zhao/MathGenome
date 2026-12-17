import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.ConcentrationFrequencies

open MeasureTheory

namespace ComplexShiftLimits.ConcentrationSpec

/-- Positive mass in a fixed bounded interval at arbitrarily large cutoffs
forces summability of the truncated squared prime increments. -/
def concentrationStatement : Prop :=
  ∀ (a : ℕ → ℝ) (R δ : ℝ), 0 < R → 0 < δ →
    (∀ M : ℕ, ∃ N : ShiftSpec.Positive, M ≤ (N : ℕ) ∧
      ENNReal.ofReal δ ≤ (ShiftSpec.uniformPrefix N : Measure ℕ)
        {n | |ConcentrationFrequenciesSpec.additiveValue a n| ≤ R}) →
    Summable (fun p : Nat.Primes ↦ min 1 (a p ^ 2) / ((p : ℕ) : ℝ))

end ComplexShiftLimits.ConcentrationSpec
