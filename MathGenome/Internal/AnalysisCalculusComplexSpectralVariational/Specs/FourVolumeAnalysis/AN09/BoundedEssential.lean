import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.C02_02

noncomputable section
namespace FourVolumeAnalysis.AN09.BoundedEssential.Spec
universe u

def spectrumType :=
  ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H],
    (H →L[ℂ] H) → Set ℂ

def essentialSpectrumValue : spectrumType :=
  fun {_} _ _ _ T => {z | ¬ C02_02.Spec.IsFredholmValue (T - z • 1)}

def weylSpectrumValue : spectrumType :=
  fun {_} _ _ _ T => {z | ¬ ∃ h : C02_02.Spec.IsFredholmValue (T - z • 1),
    C02_02.Spec.fredholmIndexValue (T - z • 1) h = 0}

def CalkinType :=
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H], Type u

abbrev CalkinValue : CalkinType :=
  fun H _ _ => ExpandedFA.Fredholm.DefinitionsSpec.CalkinValue ℂ H

def calkinProjectionType :=
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H],
    (H →L[ℂ] H) →ₐ[ℂ] CalkinValue H

def calkinProjectionValue : calkinProjectionType :=
  fun H _ _ => ExpandedFA.Fredholm.DefinitionsSpec.calkinProjectionValue ℂ H

end FourVolumeAnalysis.AN09.BoundedEssential.Spec
