import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.TransportGauge
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.D02_08
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Basic.Real.Sign

noncomputable section
open MeasureTheory
open scoped ContDiff
namespace FourVolumeAnalysis.AN09.TransportPotentialSpec
open FreeTransportSpec WaveSpec TransportGaugeSpec

def energy (v : ℝ → ℝ) (B : operatorType) (k : SymmetricSpec.selfAdjoint B)
    (F : Space →L[ℂ] Space) : Prop :=
  ∀ f : Space, Integrable (fun t : ℝ => ‖F (waveEvolutionValue B k (-t) f)‖ ^ 2) ∧
    (∫ t : ℝ, ‖F (waveEvolutionValue B k (-t) f)‖ ^ 2) =
      (∫ x, |v x|) * ‖f‖ ^ 2

def statement : Prop := ∀ (v : ℝ → ℝ), ContDiff ℝ ∞ v → HasCompactSupport v →
  ∀ V : Space →L[ℂ] Space, (∀ f, ⇑(V f) =ᵐ[volume] fun x => (v x : ℂ) * f x) →
  (v ≠ 0 → ¬ IsCompactOperator V) ∧
  ∀ (A : operatorType) (h : SymmetricSpec.selfAdjoint A) (k : selfAdjoint),
    (∀ f g : Space, (f,g) ∈ A.graph ↔ (f,g - V f) ∈ operatorValue.graph) →
    ∃ G₀ G : Space →L[ℂ] Space,
      (∀ f, ⇑(G₀ f) =ᵐ[volume] fun x => (Real.sqrt |v x| : ℂ) * f x) ∧
      (∀ f, ⇑(G f) =ᵐ[volume] fun x => ((Real.sign (v x) * Real.sqrt |v x| : ℝ) : ℂ) * f x) ∧
      (ContinuousLinearMap.adjoint G).comp G₀ = V ∧
      energy v operatorValue k G₀ ∧ energy v A h G ∧
      ∀ plus : Bool, ∃ W, HasOrdinaryWaveOperatorValue plus A h operatorValue k W ∧
        WaveCompleteValue A h W

end FourVolumeAnalysis.AN09.TransportPotentialSpec
