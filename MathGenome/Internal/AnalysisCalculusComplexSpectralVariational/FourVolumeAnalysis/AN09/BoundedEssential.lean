import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.BoundedEssential
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.C02_02
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.Fredholm.Definitions

noncomputable section
namespace FourVolumeAnalysis.AN09.BoundedEssential

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The Fredholm essential spectrum of a bounded operator. -/
def essentialSpectrum (T : H →L[ℂ] H) : Set ℂ :=
  {z | ¬ C02_02.IsFredholm (T - z • 1)}

/-- A shift lies outside the Weyl spectrum exactly when it is Fredholm of index zero. -/
def weylSpectrum (T : H →L[ℂ] H) : Set ℂ :=
  {z | ¬ ∃ h : C02_02.IsFredholm (T - z • 1),
    C02_02.fredholmIndex (T - z • 1) h = 0}

/-- The quotient by the two-sided ideal of all compact operators. -/
abbrev Calkin (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] :=
  ExpandedFA.Fredholm.Calkin ℂ H

/-- The canonical complex algebra map to the Calkin algebra. -/
def calkinProjection (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] :
    (H →L[ℂ] H) →ₐ[ℂ] Calkin H :=
  ExpandedFA.Fredholm.calkinProjection ℂ H

end FourVolumeAnalysis.AN09.BoundedEssential
