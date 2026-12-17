import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.BDeterministicCode
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Companion.ScoreDecoder

namespace ArithmeticShiftLaws.BDeterministicCode

open BDeterministicCodeSpecs ComplexShiftLimits.Companion

universe u

theorem localized : localizedStatement.{u} :=
  LocalizedCode.localized

theorem decoder : decoderStatement.{u} :=
  ScoreDecoder.decoder

end ArithmeticShiftLaws.BDeterministicCode
