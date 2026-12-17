import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.BRisk
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.BRiskData
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Companion.RiskComparisons

namespace ArithmeticShiftLaws.BRisk

universe u

theorem windowEstimates : BRiskSpecs.windowEstimatesStatement.{u} :=
  ComplexShiftLimits.Companion.RiskComparisons.windowEstimates.{u}

end ArithmeticShiftLaws.BRisk
