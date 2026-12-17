import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.ConditionalLaw
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.ShiftLaw

namespace ArithmeticShiftLaws.FixedProblemSpec

abbrev fixedPhaseProductType := Prop

/-- Assertion (P) for ordinary joint shift limits of finite tuples of fixed phases.
The default tuple is used at every nonpositive argument. -/
def fixedPhaseProductValue : fixedPhaseProductType :=
  ∀ (k : ℕ) (phases : Fin k → CoreSpec.CompletePhase) (default : Fin k → Circle)
    (N : ℕ → ℕ+) (law : ShiftLawSpec.ProcessLaw (Fin k → Circle)),
    ShiftLawSpec.IsJointShiftLimit default (fun _ i n => phases i n) N law →
      ConditionalLawSpec.hasConditionalProductValue.{0, 0} law

end ArithmeticShiftLaws.FixedProblemSpec
