import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Oscillation.CurvedPhaseData

/-! Local gradient separation and uniform oscillatory decay for AN-06, Theorem 11.2. -/

open Set
open scoped ContDiff

namespace Specs.FourierAN06.Oscillatory

open Specs.AN06.Fourier Specs.AN06.Oscillation

/-- An invertible Hessian gives quantitative separation of the gradient on a smaller ball.
The Hessian is represented as the derivative of the Euclidean gradient. -/
def localGradientSeparationType : Prop :=
  ∀ {d : ℕ} {U : Set (Euclidean d)} {φ : Euclidean d → ℝ} {x₀ : Euclidean d},
    IsOpen U → ContDiffOn ℝ ∞ φ U → x₀ ∈ U →
    Function.Bijective (fderivWithin ℝ (gradientWithin φ U) U x₀) →
    ∃ r c : ℝ, 0 < r ∧ 0 < c ∧ Metric.ball x₀ r ⊆ U ∧
      ∀ x ∈ Metric.ball x₀ r, ∀ y ∈ Metric.ball x₀ r,
        c * ‖x - y‖ ≤
          ‖gradientWithin φ (Metric.ball x₀ r) x - gradientWithin φ (Metric.ball x₀ r) y‖

/-- Decay with a constant uniform over all real frequencies and linear perturbations. -/
def separatedGradientDecayType : Prop :=
  ∀ {d : ℕ} {U : Set (Euclidean d)} {φ : Euclidean d → ℝ}
    {a : Euclidean d → ℂ} {c : ℝ},
    0 < d → IsOpen U → Convex ℝ U → ContDiffOn ℝ ∞ φ U →
    0 < c → (∀ x ∈ U, ∀ y ∈ U, c * ‖x - y‖ ≤
      ‖gradientWithin φ U x - gradientWithin φ U y‖) →
    SmoothCompactAmplitude U a →
    ∃ C : ℝ, 0 < C ∧ ∀ (lam : ℝ) (v : Euclidean d),
      ‖oscillatoryIntegral U φ a lam v‖ ≤ C * (1 + |lam|) ^ (-(d : ℝ) / 2)

end Specs.FourierAN06.Oscillatory
