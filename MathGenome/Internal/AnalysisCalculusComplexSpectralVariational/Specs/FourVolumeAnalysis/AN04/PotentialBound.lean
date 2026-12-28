import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.FourierPlane

open MeasureTheory Metric
namespace FourVolumeAnalysis.AN04.Expected

def potential_bound : Prop :=
  ∀ (h : ℂ → ℂ) (a b : ℂ) (r s R : ℝ),
    MemLp h 2 volume →
    (∀ᵐ w ∂volume, w ∉ closedBall a r → h w = 0) →
    (∀ z ∈ closedBall b s, ∀ w ∈ closedBall a r, z - w ∈ ball (0 : ℂ) R) →
    Integrable ((ball (0 : ℂ) R).indicator cauchyKernel) volume ∧
    (∀ᵐ z ∂volume.restrict (closedBall b s),
      Integrable (fun w => cauchyKernel (z - w) * h w) volume) ∧
    MemLp (cauchyPotential h) 2 (volume.restrict (closedBall b s)) ∧
    eLpNorm (cauchyPotential h) 2 (volume.restrict (closedBall b s)) ≤
      eLpNorm ((ball (0 : ℂ) R).indicator cauchyKernel) 1 volume * eLpNorm h 2 volume

def potential_continuous : Prop :=
  ∀ (h : ℂ → ℂ) (a : ℂ) (r : ℝ),
    MemLp h ⊤ volume →
    (∀ᵐ w ∂volume, w ∉ closedBall a r → h w = 0) →
    (∀ z : ℂ, Integrable (fun w => cauchyKernel (z - w) * h w) volume) ∧
    Continuous (cauchyPotential h)

end FourVolumeAnalysis.AN04.Expected
