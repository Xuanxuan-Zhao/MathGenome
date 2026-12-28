import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.D05_05
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.BeltramiFixedPoint

open MeasureTheory Filter Asymptotics
namespace FourVolumeAnalysis.AN04.Expected

/-- Applies to any supported fixed point from beltrami_fixedPoint. -/
def beltramiWeak : Prop :=
  ∀ (μ : ℂ → ℂ) (R : ℝ) (h : PlaneL2),
    (∀ᵐ z ∂volume, h z = μ z * (1 + beurling h z)) →
    (∀ᵐ z ∂volume, z ∉ Metric.closedBall (0 : ℂ) R → h z = 0) →
    let f := fun z : ℂ => z + cauchyPotential h z
    (∃ p q, HasWeakPartialsL2 Set.univ f p q ∧
      (∀ z, weakWirtinger p q z = 1 + beurling h z) ∧
      (∀ z, weakDbar p q z = h z) ∧
      ∀ᵐ z ∂volume, weakDbar p q z = μ z * weakWirtinger p q z) ∧
    (∀ z ∉ Metric.closedBall (0 : ℂ) R,
      Integrable (fun w => cauchyKernel (z - w) * h w) volume) ∧
    DifferentiableOn ℂ f (Metric.closedBall (0 : ℂ) R)ᶜ ∧
    (fun z => f z - z) =O[cocompact ℂ] (fun z : ℂ => ‖z‖⁻¹)

end FourVolumeAnalysis.AN04.Expected
