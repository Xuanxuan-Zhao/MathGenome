import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.BoundedEssential
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Algebra.Algebra.Spectrum.Basic

namespace FourVolumeAnalysis.AN09.D01_01.Spec
open BoundedEssential.Spec C02_02.Spec

def calkinIdentity : Prop :=
  ∀ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : H →L[ℂ] H),
    essentialSpectrumValue T = spectrum ℂ (calkinProjectionValue H T)

def weylUnion : Prop :=
  ∀ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : H →L[ℂ] H),
    weylSpectrumValue T = essentialSpectrumValue T ∪
      {z | ∃ h : IsFredholmValue (T - z • 1), fredholmIndexValue (T - z • 1) h ≠ 0}

def compactInvariance : Prop :=
  ∀ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T K : H →L[ℂ] H), IsCompactOperator K →
    essentialSpectrumValue (T + K) = essentialSpectrumValue T ∧
    weylSpectrumValue (T + K) = weylSpectrumValue T

def weylIntersection : Prop :=
  ∀ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : H →L[ℂ] H),
    weylSpectrumValue T = ⋂ (K : H →L[ℂ] H) (_ : IsCompactOperator K), spectrum ℂ (T + K)

end FourVolumeAnalysis.AN09.D01_01.Spec
