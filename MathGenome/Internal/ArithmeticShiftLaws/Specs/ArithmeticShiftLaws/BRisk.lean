import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.BRiskData
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Companion.RiskComparisons

namespace ArithmeticShiftLaws.BRiskSpecs

universe u

/-- Appendix B's window estimates for the risk, area, drops and mark cost of
`BRiskDataSpecs`. The finite tables give jointly measurable versions at all
prefixes. At each sufficiently large height the mark support and common tags
hold almost surely in the marks, and the sample comparisons hold on a single
reference-conull set for all admissible marks, offsets and levels. These include
the dilation inequalities, the drop identities and the one-mark expectation
bound with coefficient `θ⁻¹`. -/
def windowEstimatesStatement : Prop :=
  ComplexShiftLimits.Companion.RiskComparisonsSpec.windowEstimates.{u}

end ArithmeticShiftLaws.BRiskSpecs
