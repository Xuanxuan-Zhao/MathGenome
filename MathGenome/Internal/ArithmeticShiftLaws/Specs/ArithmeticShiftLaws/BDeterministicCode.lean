import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Companion.ScoreDecoder

namespace ArithmeticShiftLaws.BDeterministicCodeSpecs

universe u

/-- The diagonal choice of heights, the conditional log-cell law and its
density and cutoff estimates, and the simultaneous choice of marks and offset. -/
def localizedStatement : Prop :=
  ComplexShiftLimits.Companion.LocalizedCodeSpec.localizedStatement.{u}

/-- One padded high-score report in each cell determines the translated word.
The restored block uses this same report and word, the product law and cutoff,
and has vanishing weighted squared error and a uniform entropy saving. -/
def decoderStatement : Prop :=
  ComplexShiftLimits.Companion.ScoreDecoderSpec.decoderStatement.{u}

end ArithmeticShiftLaws.BDeterministicCodeSpecs
