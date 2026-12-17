import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.B5Threshold
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Companion.SingleThreshold

namespace ArithmeticShiftLaws.B5Threshold

open OrdinaryV89

universe u

theorem single : B5ThresholdSpecs.singleStatement.{u} := by
  have unitCutoff_eq : BScoresSpecs.unitCutoffValue = CodingRawSpec.integerCutoff 0 := by
    apply Subtype.ext
    norm_num [BScoresSpecs.unitCutoffValue, CodingPosteriorSpec.unitCutoff,
      CodingRawSpec.integerCutoff]
  intro Ω mΩ P O η seed
  rw [unitCutoff_eq]
  exact ComplexShiftLimits.Companion.SingleThreshold.single (Ω := Ω) seed

end ArithmeticShiftLaws.B5Threshold
