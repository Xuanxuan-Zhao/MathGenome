import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.C06_05
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.Semigroups.LumerPhillips

namespace FourVolumeAnalysis.AN09

theorem lumerPhillips_generation : LumerPhillipsSpec.generation := by
  intro 𝕜 X _ _ _ _ A hdense
  exact ExpandedFA.Semigroups.LumerPhillips.characterization A hdense

theorem lumerPhillips_consequences : LumerPhillipsSpec.consequences := by
  intro 𝕜 X _ _ _ _ A hdiss hrange
  exact ExpandedFA.Semigroups.LumerPhillips.maximal_consequences A hdiss hrange

theorem lumerPhillips_hilbert : LumerPhillipsSpec.hilbert := by
  intro 𝕜 H _ _ _ _ A
  exact ExpandedFA.Semigroups.LumerPhillips.hilbert_characterization A

end FourVolumeAnalysis.AN09
