import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.E3Separate
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.EData
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Companion.RoughSeparation

namespace ArithmeticShiftLaws.E3Separate

/-- Uniform separation of the admissible primitive twists in Appendix E.1(iii),
which cites NT-LU (11.11) with its analytic dependence on Theorem M.2. -/
theorem separation : E3SeparateSpec.separationStatement :=
  show EData.RoughSeparation from ComplexShiftLimits.Companion.RoughSeparation.separation

end ArithmeticShiftLaws.E3Separate
