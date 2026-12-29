import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.FourierScale
import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Fourier.PoissonSummation

namespace JointExpansions.AN19.PoissonScale.Expected
open Specs.AN06.Fourier.PoissonSummation (latticePoint)

def dilation_det : Prop := ∀ (n : ℕ) (δ : ℝ), 0 < δ →
  LinearMap.det (δ • (LinearMap.id : E n →ₗ[ℝ] E n)) = δ ^ n

def poisson_scale : Prop := ∀ {n : ℕ}, 1 ≤ n →
  ∀ (b : SchwartzMap (E n) ℂ) (δ : ℝ), 0 < δ →
  Summable (fun k : Fin n → ℤ => ‖b (δ • latticePoint k)‖) ∧
  Summable (fun j : Fin n → ℤ => ‖fourier b ((2 * Real.pi / δ) • latticePoint j)‖) ∧
  (∑' k : Fin n → ℤ, b (δ • latticePoint k)) =
    ((δ ^ n)⁻¹ : ℝ) • (∑' j : Fin n → ℤ, fourier b ((2 * Real.pi / δ) • latticePoint j))

end JointExpansions.AN19.PoissonScale.Expected
