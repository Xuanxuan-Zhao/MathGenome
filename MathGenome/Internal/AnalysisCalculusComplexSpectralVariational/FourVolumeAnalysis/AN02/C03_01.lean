import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN02.C03_01
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN02.D01_01

namespace FourVolumeAnalysis.AN02

theorem euclidean_inverse_function :
    Specs.FourVolumeAnalysis.AN02.euclidean_inverse_function := by
  intro n r hr _ U F a hU ha hF hb
  obtain ⟨e, he, hx, hs, hy, hl, hright, _, hinv, hd, hreg⟩ :=
    banach_inverse_function U F a hU ha (hF.of_le hr) hb
  exact ⟨e, he, hx, hs, hy, hl, hright, hF.mono hs, hreg r hF, hd, hinv⟩

end FourVolumeAnalysis.AN02
