import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.MultiplierNorm

open MeasureTheory

namespace FourVolumeAnalysis.AN04.Expected

/-- The uniqueness clause ranges over every L² solution, without a support condition. -/
def beltrami_fixedPoint : Prop :=
  ∀ (μ : ℂ → ℂ) (R : ℝ), AEMeasurable μ volume →
    (∀ᵐ z ∂volume, z ∉ Metric.closedBall (0 : ℂ) R → μ z = 0) →
    eLpNorm μ ⊤ volume < 1 →
    ∃ h : PlaneL2, (∀ᵐ z ∂volume, h z = μ z * (1 + beurling h z)) ∧
      (∀ᵐ z ∂volume, z ∉ Metric.closedBall (0 : ℂ) R → h z = 0) ∧
      ∀ g : PlaneL2, (∀ᵐ z ∂volume, g z = μ z * (1 + beurling g z)) → g = h

end FourVolumeAnalysis.AN04.Expected
