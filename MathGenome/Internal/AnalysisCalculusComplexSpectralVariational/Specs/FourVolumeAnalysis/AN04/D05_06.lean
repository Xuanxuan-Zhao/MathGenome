import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.BeltramiWeak
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.BeltramiRegular
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.SmallPerturbation
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.D05_04

open MeasureTheory Filter Asymptotics
open scoped ContDiff
namespace FourVolumeAnalysis.AN04.D05_06.Expected

def weakSolution : Prop :=
  ∀ (μ : ℂ → ℂ) (R : ℝ), AEMeasurable μ volume →
    (∀ᵐ z ∂volume, z ∉ Metric.closedBall (0 : ℂ) R → μ z = 0) →
    eLpNorm μ ⊤ volume < 1 →
    ∃ h : PlaneL2, (∀ᵐ z ∂volume, h z = μ z * (1 + beurling h z)) ∧
      (∀ g : PlaneL2, (∀ᵐ z ∂volume, g z = μ z * (1 + beurling g z)) → g = h) ∧
      (∀ᵐ z ∂volume, z ∉ Metric.closedBall (0 : ℂ) R → h z = 0) ∧
      let f := fun z : ℂ => z + cauchyPotential h z
      (∃ p q, HasWeakPartialsL2 Set.univ f p q ∧
        (∀ z, weakWirtinger p q z = 1 + beurling h z) ∧
        (∀ z, weakDbar p q z = h z) ∧
        ∀ᵐ z ∂volume, weakDbar p q z = μ z * weakWirtinger p q z) ∧
      (∀ z ∉ Metric.closedBall (0 : ℂ) R,
        Integrable (fun w => cauchyKernel (z - w) * h w) volume) ∧
      DifferentiableOn ℂ f (Metric.closedBall (0 : ℂ) R)ᶜ ∧
      (fun z => f z - z) =O[cocompact ℂ] (fun z : ℂ => ‖z‖⁻¹)

/-- The smallness threshold is uniform in the coefficient and the L² fixed point. -/
def smoothSolution : Prop :=
  ∀ R : ℝ, 0 < R → ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 2 ∧
    ∀ μ : ℂ → ℂ, ContDiff ℝ ∞ μ → HasCompactSupport μ →
    (∀ᵐ z ∂volume, z ∉ Metric.closedBall (0 : ℂ) R → μ z = 0) →
    eLpNorm μ ⊤ volume < 1 → PlaneC2Bound μ ε →
    ∀ h : PlaneL2, (∀ᵐ z ∂volume, h z = μ z * (1 + beurling h z)) →
    let f := fun z : ℂ => z + cauchyPotential h z
    let k := (eLpNorm μ ⊤ volume).toReal
    ContDiff ℝ 1 f ∧
    (∀ z w, (1 / 2 : ℝ) * dist z w ≤ dist (f z) (f w) ∧
      dist (f z) (f w) ≤ (3 / 2 : ℝ) * dist z w) ∧
    (∀ z, dbar f z = μ z * wirtinger f z ∧
      0 < LinearMap.det (fderiv ℝ f z).toLinearMap) ∧
    IsAnalyticQuasiconformal ((1 + k) / (1 - k)) Set.univ Set.univ f

end FourVolumeAnalysis.AN04.D05_06.Expected
