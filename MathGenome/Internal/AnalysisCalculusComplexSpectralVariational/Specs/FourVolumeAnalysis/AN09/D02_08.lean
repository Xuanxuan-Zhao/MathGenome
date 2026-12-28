import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.D02_05
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.D02_06

noncomputable section
open ExpandedFA.Unbounded MeasureTheory
namespace FourVolumeAnalysis.AN09.D02_08Spec
open WaveSpec SymmetricSpec
universe u v

def smooth {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {L : Type v} [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
    (A : Operator ℂ H H) (h : selfAdjoint A) (G : H →L[ℂ] L) (c : ℝ) : Prop :=
  ∀ x : H, Integrable (fun t : ℝ => ‖G (waveEvolutionValue A h (-t) x)‖ ^ 2) ∧
    (∫ t : ℝ, ‖G (waveEvolutionValue A h (-t) x)‖ ^ 2) ≤ c ^ 2 * ‖x‖ ^ 2

def statement : Prop :=
  ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {L : Type v} [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
    (A : Operator ℂ H H) (h : selfAdjoint A) (B : Operator ℂ H H) (k : selfAdjoint B)
    (G F : H →L[ℂ] L) (c d : ℝ), A.domain = B.domain →
    DuhamelSpec.domainCondition B A (ContinuousLinearMap.id ℂ H)
      ((ContinuousLinearMap.adjoint G).comp F) →
    0 ≤ c → 0 ≤ d → smooth A h G c → smooth B k F d →
    ∀ plus : Bool, ∃ W, HasOrdinaryWaveOperatorValue plus A h B k W ∧ WaveCompleteValue A h W

end FourVolumeAnalysis.AN09.D02_08Spec
