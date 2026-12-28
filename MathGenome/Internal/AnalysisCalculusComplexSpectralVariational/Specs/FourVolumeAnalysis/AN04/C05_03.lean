import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Complex.Basic

namespace Specs.FourVolumeAnalysis.AN04.C05_03

/-- The two fixed holomorphic functions have affine coefficients 1 and ζ - c. -/
def boundedKernel : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (δ : ℝ) (a b : ℂ) (E : Set ℂ),
    0 < δ → IsCompact E → IsConnected E → E ⊆ Metric.closedBall a (2 * δ) →
    a ∈ E → b ∈ E → ‖b - a‖ = 2 * δ →
    ∃ (G H : ℂ → ℂ) (c : ℂ), DifferentiableOn ℂ G Eᶜ ∧ DifferentiableOn ℂ H Eᶜ ∧
      ∀ ζ ∈ Metric.ball a (2 * δ),
        let r := fun z => G z - (c - ζ) * H z
        DifferentiableOn ℂ r Eᶜ ∧
        (∀ z ∈ Eᶜ, ‖r z‖ ≤ C / δ) ∧
        ∀ z : ℂ, 20 * δ ≤ ‖z - ζ‖ →
          ‖r z - 1 / (z - ζ)‖ ≤ C * δ^2 / ‖z - ζ‖^3

end Specs.FourVolumeAnalysis.AN04.C05_03
