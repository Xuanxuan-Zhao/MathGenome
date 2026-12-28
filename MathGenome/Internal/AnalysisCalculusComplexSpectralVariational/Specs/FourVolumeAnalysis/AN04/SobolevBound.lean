import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.SobolevMultiply
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.BeltramiFixedPoint

open MeasureTheory
open scoped ContDiff
namespace FourVolumeAnalysis.AN04.Expected

def beltrami_h2Bound : Prop :=
  ∃ CM : ℝ, 0 < CM ∧ ∀ R : ℝ, ∃ CR : ℝ, 0 < CR ∧
    ∀ (μ : ℂ → ℂ) (M : ℝ), ContDiff ℝ ∞ μ →
    (∀ᵐ z ∂volume, z ∉ Metric.closedBall (0 : ℂ) R → μ z = 0) →
    PlaneC2Bound μ M → M ≤ 1 / 2 → CM * M ≤ 1 / 2 →
    tsupport μ ⊆ Metric.closedBall 0 R ∧
    ∃ h : PlaneL2, (∀ᵐ z ∂volume, h z = μ z * (1 + beurling h z)) ∧
      MemPlaneH2 h ∧ planeH2Norm h ≤ 2 * CR * M ∧
      ∀ g : PlaneL2, (∀ᵐ z ∂volume, g z = μ z * (1 + beurling g z)) → g = h

end FourVolumeAnalysis.AN04.Expected
