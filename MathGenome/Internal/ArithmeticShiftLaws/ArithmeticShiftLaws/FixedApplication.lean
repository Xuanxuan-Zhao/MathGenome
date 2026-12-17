import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.FixedApplication
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.FibreLaw
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.A2Inverse
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.A3Independence

namespace ArithmeticShiftLaws.FixedApplication

/-- Assertion (P) follows from the fibre prescription using the proved
inverse and residual factorization estimates. -/
theorem fixedPhaseProduct : FixedApplicationSpec.fixedPhaseProductStatement :=
  FibreLaw.fixedPhaseProduct A2Inverse.phaseInverse residualFactorization

end ArithmeticShiftLaws.FixedApplication
