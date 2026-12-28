import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.SemigroupSpectrum
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.Semigroups.SpectralInclusion
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.Semigroups.PointSpectralMapping
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.Semigroups.EventuallyNormContinuousSpectralMapping

open ExpandedFA.Semigroups C0SemigroupSpec PointSpectralMappingSpec
open scoped NNReal

namespace FourVolumeAnalysis.AN09

theorem semigroupSpectralInclusion :
  ∀ {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    (T : C0Semigroup ℂ X) (t : ℝ≥0), 0 < t →
    (fun z : ℂ => Complex.exp ((t : ℝ) • z)) '' spectrumValue (generatorValue T) ⊆
      spectrum ℂ (T.operators t) \ {0} := SpectralInclusion.spectral_inclusion

theorem semigroupPointSpectralMapping :
  ∀ {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    (T : C0Semigroup ℂ X) (t : ℝ≥0), 0 < t →
    (fun z : ℂ => Complex.exp ((t : ℂ) * z)) '' generatorPointSpectrum (generatorValue T) =
      operatorPointSpectrum (T.operators t) \ {0} := by
  intro X _ _ _ T t ht
  exact (PointSpectralMapping.point_spectral_mapping T t ht).symm

theorem semigroupSpectralMapping :
  ∀ {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    (T : C0Semigroup ℂ X), (∃ b : ℝ≥0, ContinuousOn T.operators (Set.Ioi b)) →
    ∀ t : ℝ≥0, 0 < t →
    (fun z : ℂ => Complex.exp ((t : ℝ) • z)) '' spectrumValue (generatorValue T) =
      spectrum ℂ (T.operators t) \ {0} := by
  intro X _ _ _ T htail t ht
  exact (EventuallyNormContinuousSpectralMapping.spectral_mapping T htail t ht).symm

end FourVolumeAnalysis.AN09
