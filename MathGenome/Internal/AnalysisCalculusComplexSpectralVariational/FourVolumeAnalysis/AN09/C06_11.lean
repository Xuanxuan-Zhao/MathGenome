import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.C06_11
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.SemigroupSpectrum
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.SemigroupGap

open ExpandedFA.Semigroups C0SemigroupSpec

namespace FourVolumeAnalysis.AN09

theorem spectralMappingForSemigroups :
    Specs.FourVolumeAnalysis.AN09.spectralMappingForSemigroups := by
  refine ⟨semigroupSpectralInclusion, semigroupPointSpectralMapping,
    semigroupSpectralMapping, semigroupGap, ?_⟩
  obtain ⟨Q, U, _, _, _, _, _, _, _, _, _, _, hmem, homit⟩ := semigroupGap
  refine ⟨U.positive, ?_, ?_⟩
  · simpa using semigroupSpectralInclusion U.positive 1 zero_lt_one
  · intro h
    exact homit (h ⟨hmem, by simp⟩)

end FourVolumeAnalysis.AN09
