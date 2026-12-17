import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.CharA
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.FiniteRank
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.ConvolutionForm

namespace ArithmeticShiftLaws

/-- Theorem A, comparing finite coprime rank with the three function classes. -/
theorem finiteCoprimeRank_characterization : CharASpec.characterizationStatement := by
  intro F
  have h := finiteCoprimeRank_iff_inScalarClass F
  exact ⟨h, h.trans (scalarClass_iff_primePowerConvolution F),
    h.trans (scalarClass_iff_generatedConvolution F)⟩

theorem finiteCoprimeRankClass_pointwiseMul : CharASpec.pointwiseMulStatement := by
  intro F G hF hG
  exact scalarClass_pointwiseMul hF hG

theorem finiteCoprimeRank_zero : CharASpec.zeroStatement := by
  intro F hF
  have hr := coprimeRank_eq_zero_of_eqOnPositive hF
  have hm := minimumDimension_eq_one_of_eqOnPositive hF
  have hfinite : coprimeRank F < ⊤ := by
    rw [hr]
    exact bot_lt_top
  exact ⟨hr, hm, (finiteCoprimeRank_iff_inScalarClass F).mp hfinite⟩

end ArithmeticShiftLaws
