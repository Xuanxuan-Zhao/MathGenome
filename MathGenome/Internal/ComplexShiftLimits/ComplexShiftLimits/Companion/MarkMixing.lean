import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Companion.MarkMixing
import MathGenome.Internal.ShiftLimits.ShiftLimits.Coding.Mixing

namespace ComplexShiftLimits.Companion.MarkMixing

open MarkMixingSpec

theorem unbiasedWeights : unbiasedWeightsStatement := by
  intro F hF C₀ D₀ hparam
  exact ShiftLimits.Coding.Mixing.unbiasedWeights F hF C₀ D₀ hparam.1 hparam.2

theorem preservesSampleMarginal : preservesSampleMarginalStatement := by
  intro F hF C₀ D₀ hparam
  exact ShiftLimits.Coding.Mixing.preservesSampleMarginal F hF C₀ D₀ hparam.1 hparam.2

theorem weightMixing : weightMixingStatement := by
  intro F hF C₀ D₀ hparam ε hε
  exact OrdinaryV89.CodingMixing.weightMixing F hF C₀ D₀ hparam.1 hparam.2 ε hε

theorem adaptiveMixing : adaptiveMixingStatement := by
  intro F hF h hh C₀ D₀ hparam ε hε
  exact OrdinaryV89.CodingMixing.adaptiveMixing F hF h hh C₀ D₀ hparam.1 hparam.2 ε hε

end ComplexShiftLimits.Companion.MarkMixing
