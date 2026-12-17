import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.B3Mixing
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Companion.MarkMixing

namespace ArithmeticShiftLaws.B3Mixing

open B3MixingSpecs
open ComplexShiftLimits.Companion

universe u

theorem unbiasedWeights : unbiasedWeightsStatement :=
  MarkMixing.unbiasedWeights

theorem preservesSampleMarginal : preservesSampleMarginalStatement :=
  MarkMixing.preservesSampleMarginal

theorem weightMixing : weightMixingStatement.{u} := by
  simpa only [weightMixingStatement, MarkMixingSpec.weightMixingStatement,
    OrdinaryV89.CodingMixingSpec.mass, OrdinaryV89.CodingMixingSpec.law, mul_one] using!
    MarkMixing.weightMixing.{u}

theorem adaptiveMixing : adaptiveMixingStatement :=
  MarkMixing.adaptiveMixing

end ArithmeticShiftLaws.B3Mixing
