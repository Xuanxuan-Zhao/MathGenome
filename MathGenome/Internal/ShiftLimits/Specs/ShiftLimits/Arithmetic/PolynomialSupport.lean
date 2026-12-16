import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Laws.Process
import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Phases.Phase
import Mathlib.Analysis.SpecialFunctions.Pow.Real

open MeasureTheory

namespace ShiftLimits.PolynomialSupportSpec

/-- Evaluate a polynomial with coefficients in the circle, written multiplicatively.
The integer powers in the exponents evaluate the monomials at all signed sites. -/
noncomputable def polynomialPhasePath (d : ℕ) (b : Fin (d + 1) → Circle) : ProcessSpec.Path Circle :=
  fun h => ∏ k, b k ^ (h ^ (k : ℕ))

abbrev polynomialPhasePathType := type_of% @polynomialPhasePath

/-- Every shift limit of polynomially bounded twists is carried by the degree-at-most
  d polynomial phase paths. The same coefficients work simultaneously at all sites. -/
def twistPolynomialSupportStatement : Prop :=
  ∀ (C : ℝ) (d : ℕ) (t : ℕ → ℝ) (N : ℕ → ℕ+)
    (μ : ProcessSpec.ProcessLaw Circle), C < (d : ℝ) →
    (∀ j, |t j| ≤ (N j : ℕ) ^ C) →
    ProcessSpec.IsShiftLimitAlong (fun j => (Phase.twist (t j)).circleExtend) N μ →
    ∀ᵐ x ∂(μ : Measure (ProcessSpec.Path Circle)),
      ∃ b : Fin (d + 1) → Circle, x = polynomialPhasePath d b

end ShiftLimits.PolynomialSupportSpec
