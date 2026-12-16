import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Arithmetic.PowerData

namespace ShiftLimits.RecoverIiSpec

/-- The arithmetic entropy criterion implies Theorem 4.1(ii) for varying rows. -/
def statement : Prop :=
  ∀ α : ℝ, ArcSpec.IsArcLength α →
    PowerDataSpec.ArithmeticEntropyCriterion α → PowerDataSpec.RowIndependenceCondition

end ShiftLimits.RecoverIiSpec
