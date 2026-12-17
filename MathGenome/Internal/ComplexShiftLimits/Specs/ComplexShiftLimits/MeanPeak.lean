import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Shift
import Mathlib.NumberTheory.LSeries.Basic

open scoped BigOperators

namespace ComplexShiftLimits.MeanPeakSpec

/-- A large ordinary prefix mean forces a uniform bounded-frequency peak
of the Dirichlet series on the line of real part `1+1/log N`. -/
def meanPeakStatement : Prop :=
  ∀ δ : ℝ, 0 < δ →
    ∃ (η T : ℝ) (N₀ : ℕ), 0 < η ∧ 0 < T ∧ 2 ≤ N₀ ∧
      ∀ (N : ℕ), N₀ ≤ N → ∀ v : ShiftSpec.Phase,
        δ * (N : ℝ) ≤ ‖∑ n ∈ Finset.Icc 1 N, (v n : ℂ)‖ →
        ∃ t : ℝ, |t| ≤ T ∧
          η * Real.log (N : ℝ) ≤
            ‖LSeries (fun n => (v n : ℂ))
              ((↑(1 + 1 / Real.log (N : ℝ)) : ℂ) + (t : ℂ) * Complex.I)‖

end ComplexShiftLimits.MeanPeakSpec
