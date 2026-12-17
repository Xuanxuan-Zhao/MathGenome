import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Companion.AnalyticData

open Filter

namespace ComplexShiftLimits.Companion.RoughSeparationSpec

open AnalyticDataSpec

/-- NT-LU (11.11) in the companion's squared-norm convention, with a constant
and an eventual range uniform over both admissible primitive twists. -/
def lowerBoundStatement : Prop :=
  ∃ c : ℝ, 0 < c ∧
    ∀ᶠ X : ℝ in atTop, ∀ a b : ModelPair,
      AdmissiblePair X a → AdmissiblePair X b →
      (a.xi ≠ b.xi ∨ 1 ≤ |a.tau - b.tau|) →
      c * logLog X ≤ roughPairDistance X a b

/-- Companion §22(iii). The starting scale for any prescribed distance is
independent of both admissible primitive twists. -/
def separationStatement : Prop :=
  ∀ B : ℝ, ∀ᶠ X : ℝ in atTop, ∀ a b : ModelPair,
    AdmissiblePair X a → AdmissiblePair X b →
    (a.xi ≠ b.xi ∨ 1 ≤ |a.tau - b.tau|) →
    B ≤ roughPairDistance X a b

end ComplexShiftLimits.Companion.RoughSeparationSpec
