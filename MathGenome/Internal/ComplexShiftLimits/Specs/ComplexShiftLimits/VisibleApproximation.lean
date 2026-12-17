import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Approximation
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.ConditionalStrength

open MeasureTheory

namespace ComplexShiftLimits.VisibleApproximationSpec

open ShiftSpec ApproximationSpec ConditionalStrengthSpec

/-- Nonzero conditional harmonic on a realization of the word law. The
conditioning field is generated solely by observations at the other sites. -/
def HasVisibleHarmonic (X : ProcessLaw Circle) (b : ℤ) : Prop :=
  ∃ μ : ProcessLaw ((ResidueSpec.ProfiniteInt × Circle) × ℂ),
    μ.map observe = X.map (fun x h => (x h : ℂ)) ∧
    0 < conditionalNorm μ otherSites b

/-- A bounded-distance approximation at height at most the cutoff gives
a visible harmonic in some ordinary shift limit of the original phase. -/
def visibleApproximationStatement : Prop :=
  ∀ (g : Phase) (b : Positive) (N : ℕ → Positive)
    (χ : ResidueSpec.ModelCharacter) (s : ℕ → ℝ),
    IsFixedCharacterApproximation (g ^ (b : ℕ)) N χ s →
    (∀ j, |s j| ≤ ((N j : ℕ) : ℝ)) →
    ∃ X ∈ shiftLimitSet g.circleExtend, HasVisibleHarmonic X ((b : ℕ) : ℤ)

end ComplexShiftLimits.VisibleApproximationSpec
