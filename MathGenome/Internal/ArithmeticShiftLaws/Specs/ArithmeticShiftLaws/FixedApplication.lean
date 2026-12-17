import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.FixedProblem

namespace ArithmeticShiftLaws.FixedApplicationSpec

/-- Every ordinary joint shift limit of a finite tuple of fixed completely
multiplicative phases has the conditional product property. -/
def fixedPhaseProductStatement : Prop :=
  FixedProblemSpec.fixedPhaseProductValue

end ArithmeticShiftLaws.FixedApplicationSpec
