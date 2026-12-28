import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.SemigroupSpectrum
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.SemigroupGap

open ExpandedFA.Semigroups C0SemigroupSpec
open FourVolumeAnalysis.AN09

namespace Specs.FourVolumeAnalysis.AN09

universe u

/-- Theorem 4.11, including the diagonal example and strictness at time one. -/
def spectralMappingForSemigroups : Prop :=
  semigroupSpectralInclusion.{u} ∧
  semigroupPointSpectralMapping.{u} ∧
  semigroupSpectralMapping.{u} ∧
  SemigroupGapSpec.gap ∧
  ∃ T : C0Semigroup ℂ PVMSpec.SeqHilbert,
    Complex.exp '' spectrumValue (generatorValue T) ⊂
      spectrum ℂ (T.operators 1) \ {0}

end Specs.FourVolumeAnalysis.AN09
