import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN15.HessianCongruence
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN15.UniformInverse

open Metric Filter Topology Set
open scoped ContDiff
namespace JointExpansions.AN15

/-- The argument z of each phase is displacement from its critical point. -/
def QuadraticCharts {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ι → E → ℝ) (b : ℝ) : Prop :=
  ∃ Y Z : ι → E → E,
    (∀ i, Y i 0 = 0 ∧ fderiv ℝ (Y i) 0 = ContinuousLinearMap.id ℝ E ∧
      InjOn (Y i) (closedBall 0 b)) ∧
    (∀ i z, z ∈ closedBall (0 : E) b →
      ContDiffAt ℝ ∞ (Y i) z ∧
      ‖fderiv ℝ (Y i) z - ContinuousLinearMap.id ℝ E‖ ≤ 1/2 ∧
      f i z = f i 0 + (1/2 : ℝ) * hess (f i) 0 (Y i z) (Y i z)) ∧
    (∀ i y, y ∈ ball (0 : E) (b/2) →
      Z i y ∈ ball (0 : E) b ∧ Y i (Z i y) = y ∧
      ContDiffAt ℝ ∞ (Z i) y ∧ ‖fderiv ℝ (Z i) y‖ ≤ 2) ∧
    (∀ n : ℕ, ∃ C : ℝ, ∀ i z, z ∈ closedBall (0 : E) b →
      ‖iteratedFDeriv ℝ n (Y i) z‖ ≤ C) ∧
    (∀ n : ℕ, ∃ C : ℝ, ∀ i y, y ∈ ball (0 : E) (b/2) →
      ‖iteratedFDeriv ℝ n (Z i) y‖ ≤ C)

def ExpectedQuadraticFamily : Prop :=
  ∀ {d : ℕ} (ι : Type),
  let E := EuclideanSpace ℝ (Fin d)
  ∀ (φ : ι → E → ℝ) (c : ι → E) (a : ℝ), 0 < a →
  let f := fun i z => φ i (c i + z)
  (∀ i, ContDiffOn ℝ ∞ (f i) (ball 0 a) ∧ RegularCenter (f i)) →
  (∀ n : ℕ, 0 < n → ∃ C : ℝ, ∀ i z, z ∈ ball (0 : E) a →
    ‖iteratedFDeriv ℝ n (f i) z‖ ≤ C) →
  (∃ C : ℝ, ∀ i, ‖(hess (f i) 0).inverse‖ ≤ C) →
  ∃ b > 0, b < a ∧ QuadraticCharts f b

def ExpectedQuadraticChart : Prop :=
  ∀ {d : ℕ},
  let E := EuclideanSpace ℝ (Fin d)
  ∀ (φ : E → ℝ) (x₀ : E),
  let f := fun z => φ (x₀ + z)
  (∀ᶠ z in 𝓝 (0 : E), ContDiffAt ℝ ∞ f z) → RegularCenter f →
  ∃ b > 0, QuadraticCharts (fun _ : Unit => f) b
end JointExpansions.AN15
