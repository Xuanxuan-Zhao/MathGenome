import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Arithmetic.PowerData

namespace ShiftLimits.RecoverISpec

/-- The universal arithmetic entropy criterion implies Theorem 4.1(i),
with uniform bounds along the entire sequence defining the shift limit. -/
def recoverIStatement : Prop :=
  ∀ α : ℝ, ArcSpec.IsArcLength α →
    PowerDataSpec.ArithmeticEntropyCriterion α → PowerDataSpec.MomentInverseCondition

end ShiftLimits.RecoverISpec
