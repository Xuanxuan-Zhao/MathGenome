import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Noncomplete
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.NoncompleteLaw
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.GeneralPrediction
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.GeneralFull

namespace ComplexShiftLimits.Noncomplete

open ShiftSpec PowerCorrectionSpec GeneralModulusSpec NoncompleteSpec

theorem modelConclusions : modelConclusionsStatement := by
  intro d hd
  obtain ⟨hpos, hlive⟩ := NoncompleteLaw.liveProbability d hd
  exact ⟨hpos, hlive, GeneralPrediction.prediction d hd⟩

theorem ordinaryLimit : ordinaryLimitStatement := by
  intro f N μ hf hlim
  by_cases hz : μ = BadPrimesSpec.zeroLaw
  · exact Or.inl ⟨hz, GeneralPrediction.zero⟩
  · obtain ⟨d, s, h1, hbad, ha, hJ, hs, hd, hdrift, hphase, hmarked, hμ, hcentre⟩ :=
      NoncompleteLaw.necessity f N μ hf hlim hz
    exact Or.inr ⟨d, s, h1, hbad, ha, hJ, hs, hd, hdrift, hphase, hmarked, hμ, hz,
      hcentre, modelConclusions d hd⟩

theorem realization : realizationStatement := NoncompleteLaw.sufficiency

theorem classification : classificationStatement := by
  intro μ
  constructor
  · rintro ⟨hz, f, N, hf, hlim⟩
    obtain ⟨d, _, _, _, _, _, _, hd, _, _, _, hμ, _⟩ :=
      NoncompleteLaw.necessity f N μ hf hlim hz
    exact ⟨d, hd, hμ⟩
  · rintro ⟨d, hd, rfl⟩
    obtain ⟨g, N, _, _, _, _, hf, _, _, _, _, _, _, hlim, hz⟩ := realization d hd
    exact ⟨hz, fromCorrection d.correction d.logWeight g, N, hf, hlim⟩

theorem fullErgodic : fullErgodicStatement := GeneralFull.fullErgodic

end ComplexShiftLimits.Noncomplete
