import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Coding.Weighted
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingWeighted

namespace ShiftLimits.Coding.Weighted

universe u

/-- Weighted coding with an absolute entropy saving exponent. -/
theorem weighted : WeightedSpec.WeightedStatement.{u} :=
  OrdinaryV89.CodingWeighted.weighted

end ShiftLimits.Coding.Weighted
