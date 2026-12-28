import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.Cuts

open Set Metric
open scoped ContDiff

namespace FourVolumeAnalysis.AN04.Expected

/-- The same approximant works for every uniform bound on the Wirtinger derivative. -/
def replaceKernel : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (K : Set ℂ), IsCompact K → IsConnected Kᶜ →
    ∀ δ : ℝ, 0 < δ → ∀ Φ : ℂ → ℂ, ContDiff ℝ ∞ Φ → HasCompactSupport Φ →
    DifferentiableOn ℂ Φ {z | δ < infDist z Kᶜ} →
    ∃ (U : Set ℂ) (F : ℂ → ℂ), IsOpen U ∧ K ⊆ U ∧ DifferentiableOn ℂ F U ∧
      ∀ B : ℝ, 0 ≤ B → (∀ w, ‖dbar Φ w‖ ≤ B) → ∀ z ∈ K, ‖F z - Φ z‖ ≤ C * δ * B

end FourVolumeAnalysis.AN04.Expected
