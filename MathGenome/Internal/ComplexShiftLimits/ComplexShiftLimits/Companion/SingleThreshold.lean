import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Companion.SingleThreshold
import MathGenome.Internal.ShiftLimits.ShiftLimits.Coding.Single

open Filter OrdinaryV89

namespace ComplexShiftLimits.Companion.SingleThreshold

universe u

theorem single : SingleThresholdSpec.singleStatement.{u} := by
  intro Ω mΩ P O η seed
  have upstream := ShiftLimits.Coding.Single.single (Ω := Ω) seed
  obtain ⟨P', O', rescale, hprefix, hvalue, hsign, bound⟩ := upstream
  have cutoff_eq : CodingRawSpec.integerCutoff 0 = CodingRecenterSpec.unitCutoff := by
    apply Subtype.ext
    norm_num [CodingRawSpec.integerCutoff, CodingRecenterSpec.unitCutoff]
  have hunit : P'.M (CodingRawSpec.integerCutoff 0) = P.M seed.T₀ :=
    cutoff_eq ▸ hprefix
  refine ⟨P', O', rescale, hunit, hvalue, hsign, ?_⟩
  intro C₀ D₀ hparams ε hε
  filter_upwards [bound C₀ D₀ hparams.1 hparams.2 ε hε] with H hH
  intro b d w s Q hb hd hQ hval
  rw [rescale.residue, rescale.dilation, hunit]
  exact hH b d w s Q hb hd hQ hval

end ComplexShiftLimits.Companion.SingleThreshold
