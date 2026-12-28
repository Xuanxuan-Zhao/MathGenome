import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.SmoothExtension

namespace FourVolumeAnalysis.AN04.Expected

/-- Holomorphicity of the mollified extension on the open inner region. -/
def smoothInterior : Prop :=
  ∀ (K : Set ℂ) (F : ℂ → ℂ), Continuous F → DifferentiableOn ℂ F (interior K) →
    ∀ ρ, PlaneMollifier ρ → ∀ δ : ℝ, 0 < δ →
      ∀ z : ℂ, δ < Metric.infDist z Kᶜ → DifferentiableAt ℂ (planeSmooth F ρ δ) z

end FourVolumeAnalysis.AN04.Expected
