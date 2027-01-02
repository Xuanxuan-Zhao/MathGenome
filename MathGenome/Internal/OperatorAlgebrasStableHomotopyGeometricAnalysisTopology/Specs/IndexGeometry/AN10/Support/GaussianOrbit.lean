import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.C05.Topologies
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

noncomputable section
namespace IndexGeometry.AN10.GaussianOrbit.Spec
open Star.Spec C05.Spec Filter MeasureTheory
universe u

def kernel (n : ℕ) (z : ℂ) (t : ℝ) : ℂ :=
  (Real.sqrt (n / Real.pi) : ℂ) * Complex.exp (-(n : ℂ) * ((t : ℂ) - z)^2)

def gaussianOrbit : Prop :=
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (M : StarSubalgebra ℂ (Operator H)), isVonNeumann H M →
    ∀ α : ℝ → (M ≃⋆ₐ[ℂ] M), (∀ x, α 0 x = x) →
    (∀ s t x, α (s+t) x = α s (α t x)) →
    (∀ x, @Continuous ℝ _ _ (wot H) (fun t => (α t x).val)) →
    ∀ x : M, @Continuous ℝ _ _ (strongStar H) (fun t => (α t x).val) ∧
    ∃ X : ℕ → ℂ → M,
      (∀ n : ℕ, 0 < n →
        (∀ z ξ, Integrable (fun t : ℝ => kernel n z t • (α t x).val ξ) ∧
          (X n z).val ξ = ∫ t : ℝ, kernel n z t • (α t x).val ξ) ∧
        Differentiable ℂ (X n) ∧
        (∀ z : ℂ, ‖X n z‖ ≤ Real.exp (n * z.im^2) * ‖x‖) ∧
        (∀ (s : ℝ) (z : ℂ), X n (z + s) = α s (X n z))) ∧
      (∀ n, ‖X n 0‖ ≤ ‖x‖) ∧
      Tendsto (fun n => (X n 0).val) atTop (@nhds _ (strongStar H) x.val)

end IndexGeometry.AN10.GaussianOrbit.Spec
