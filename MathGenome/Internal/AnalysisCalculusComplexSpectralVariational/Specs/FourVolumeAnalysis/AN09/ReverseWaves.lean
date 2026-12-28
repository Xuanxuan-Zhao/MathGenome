import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.WaveDefs
import Mathlib.Analysis.InnerProductSpace.Adjoint

open ExpandedFA.Unbounded
namespace FourVolumeAnalysis.AN09.ReverseWavesSpec
open WaveSpec SymmetricSpec
universe u v

def rangeAC : Prop :=
  ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {K : Type v} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (plus : Bool) (A : Operator ℂ H H) (h : selfAdjoint A)
    (A₀ : Operator ℂ K K) (h₀ : selfAdjoint A₀) (J W : K →L[ℂ] H),
    HasWaveOperatorValue plus A h A₀ h₀ J W →
    Set.range W ⊆ (acSpaceValue A h : Set H)

def initial : Prop :=
  ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (plus : Bool) (A : Operator ℂ H H) (h : selfAdjoint A)
    (A₀ : Operator ℂ H H) (h₀ : selfAdjoint A₀) (W : H →L[ℂ] H),
    HasOrdinaryWaveOperatorValue plus A h A₀ h₀ W →
    ContinuousLinearMap.adjoint W * W = acProjectionValue A₀ h₀

def reverse : Prop :=
  ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (plus : Bool) (A : Operator ℂ H H) (h : selfAdjoint A)
    (A₀ : Operator ℂ H H) (h₀ : selfAdjoint A₀) (W V : H →L[ℂ] H),
    HasOrdinaryWaveOperatorValue plus A h A₀ h₀ W →
    HasOrdinaryWaveOperatorValue plus A₀ h₀ A h V →
    V = ContinuousLinearMap.adjoint W ∧
    W * ContinuousLinearMap.adjoint W = acProjectionValue A h ∧
    WaveCompleteValue A h W ∧ WaveCompleteValue A₀ h₀ V

end FourVolumeAnalysis.AN09.ReverseWavesSpec
