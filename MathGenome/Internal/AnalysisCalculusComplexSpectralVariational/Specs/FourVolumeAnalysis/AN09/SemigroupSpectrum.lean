import MathGenome.Internal.FunctionalAnalysis.Specs.ExpandedFA.Semigroups.PointSpectralMapping
import MathGenome.Internal.FunctionalAnalysis.Specs.ExpandedFA.Semigroups.EventuallyNormContinuousSpectralMapping

open ExpandedFA.Semigroups C0SemigroupSpec PointSpectralMappingSpec
open scoped NNReal

namespace Specs.FourVolumeAnalysis.AN09

def semigroupSpectralInclusion : Prop :=
  ∀ {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    (T : C0Semigroup ℂ X) (t : ℝ≥0), 0 < t →
    (fun z : ℂ => Complex.exp ((t : ℝ) • z)) '' spectrumValue (generatorValue T) ⊆
      spectrum ℂ (T.operators t) \ {0}

def semigroupPointSpectralMapping : Prop :=
  ∀ {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    (T : C0Semigroup ℂ X) (t : ℝ≥0), 0 < t →
    (fun z : ℂ => Complex.exp ((t : ℂ) * z)) '' generatorPointSpectrum (generatorValue T) =
      operatorPointSpectrum (T.operators t) \ {0}

def semigroupSpectralMapping : Prop :=
  ∀ {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    (T : C0Semigroup ℂ X), (∃ b : ℝ≥0, ContinuousOn T.operators (Set.Ioi b)) →
    ∀ t : ℝ≥0, 0 < t →
    (fun z : ℂ => Complex.exp ((t : ℝ) • z)) '' spectrumValue (generatorValue T) =
      spectrum ℂ (T.operators t) \ {0}

end Specs.FourVolumeAnalysis.AN09
