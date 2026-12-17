import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.EWordMean
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Companion.WordMean

namespace ArithmeticShiftLaws.EWordMean

open EWordMeanSpec
open ComplexShiftLimits.Companion

theorem wordMean : wordMeanStatement :=
  WordMean.wordMean

theorem wordMeanBound : wordMeanBoundStatement :=
  ShiftLimits.Mixing.WordAverage.wordMeanBound

theorem baseCountExample : baseCountExampleStatement :=
  WordMean.baseCountExample

theorem intervalMeanBound : intervalMeanBoundStatement :=
  WordMean.intervalMeanBound

end ArithmeticShiftLaws.EWordMean
