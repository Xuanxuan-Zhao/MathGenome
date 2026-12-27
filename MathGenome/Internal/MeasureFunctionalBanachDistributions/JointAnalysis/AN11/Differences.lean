import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.C06_01
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.Differences
import MathGenome.Internal.HarmonicAnalysis02.FourierAN06.Scales.HigherDifferenceCharacterization

open Specs.JointAnalysis.AN11.Differences
namespace JointAnalysis.AN11.Differences

theorem higherDifferences : higherDifferencesType := by
  intro d hd r s p q hp hq m hs hsm
  have hm : 0 < m := by exact_mod_cast (hs.trans hsm)
  obtain ⟨A, B, hA, hAfin, hB, hBfin, bounds, membership⟩ :=
    @FourierAN06.Scales.higherDifference_characterization d hd r p q hp hq m s hm hs hsm
  refine ⟨⟨A, B, hA, hAfin, hB, hBfin, bounds⟩, fun T => ?_⟩
  rw [membership T]
  constructor
  · rintro ⟨f, ⟨hf, hfin⟩, _⟩
    exact ⟨f, hf, hfin, fun g hg =>
      AN06.Fourier.Tempered.regularLp_injective (hg.trans hf.symm)⟩
  · rintro ⟨f, hf, hfin, hu⟩
    exact ⟨f, ⟨hf, hfin⟩, fun g hg => hu g hg.1⟩

theorem diagonalDifferences : diagonalDifferencesType := by
  intro d hd r s p hp _ m hs hsm
  exact @higherDifferences d hd r s p p hp hp m hs hsm

theorem firstDifferences : firstDifferencesType := by
  intro d hd r s p q hp hq hs hs1
  exact @higherDifferences d hd r s p q hp hq 1 hs (by simpa using hs1)

end JointAnalysis.AN11.Differences
