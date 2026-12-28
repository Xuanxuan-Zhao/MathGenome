import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.C05_01

namespace FourVolumeAnalysis.AN17.Expected

def DerivativeBoundNearNoncriticalLevel : Prop :=
  ∀ {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (J : X → ℝ) (hJ : ContDiff ℝ 1 J) (c : ℝ),
    PalaisSmaleAt J hJ c → ¬ IsCriticalValue J hJ c →
    ∃ δ > (0 : ℝ), ∃ σ > (0 : ℝ), ∀ x : X, |J x - c| ≤ 2 * δ → σ ≤ ‖fderiv ℝ J x‖

end FourVolumeAnalysis.AN17.Expected
