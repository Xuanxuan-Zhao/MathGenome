import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Laws.ShiftEntropy

open MeasureTheory
open scoped BigOperators

namespace ShiftLimits.PolynomialEntropySpec

open ProcessSpec EntropySpec

/-- Almost every path has one set of real coefficients, valid at all integer sites.
The angle is measured in turns, as in `ProcessSpec.circleExp`. -/
def polynomialPhaseEntropyZeroStatement : Prop :=
  ∀ (d : ℕ) (μ : ProcessLaw Circle), Stationary μ →
    (∀ᵐ x ∂(μ : Measure (Path Circle)), ∃ c : Fin (d + 1) → ℝ,
      ∀ h : ℤ, x h = circleExp (∑ j, c j * (h : ℝ) ^ (j : ℕ))) →
    processEntropy μ = 0

end ShiftLimits.PolynomialEntropySpec
