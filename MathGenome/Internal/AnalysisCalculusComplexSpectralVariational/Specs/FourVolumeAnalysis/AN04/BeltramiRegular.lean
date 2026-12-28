import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.SobolevBound

open MeasureTheory
open scoped ContDiff
namespace FourVolumeAnalysis.AN04.Expected

def beltramiRegular : Prop :=
  ∃ CE CM : ℝ, 0 < CE ∧ 0 < CM ∧ ∀ R : ℝ, ∃ CR : ℝ, 0 < CR ∧
    ∀ (μ : ℂ → ℂ) (M : ℝ), ContDiff ℝ ∞ μ →
    (∀ᵐ z ∂volume, z ∉ Metric.closedBall (0 : ℂ) R → μ z = 0) →
    PlaneC2Bound μ M → M ≤ 1 / 2 → CM * M ≤ 1 / 2 →
    ∀ h : PlaneL2, (∀ᵐ z ∂volume, h z = μ z * (1 + beurling h z)) →
    let v := cauchyPotential h
    let f := fun z => z + v z
    (∀ z : ℂ, Integrable (fun w => cauchyKernel (z - w) * h w) volume) ∧
    ContDiff ℝ 1 v ∧ Continuous (wirtinger v) ∧ Continuous (dbar v) ∧
    wirtinger v =ᵐ[volume] beurling h ∧ dbar v =ᵐ[volume] h ∧
    (∀ z, ‖fderiv ℝ v z‖ ≤ 4 * CE * CR * M) ∧
    ∀ z, wirtinger f z = 1 + wirtinger v z ∧ dbar f z = dbar v z ∧
      dbar f z = μ z * wirtinger f z

end FourVolumeAnalysis.AN04.Expected
