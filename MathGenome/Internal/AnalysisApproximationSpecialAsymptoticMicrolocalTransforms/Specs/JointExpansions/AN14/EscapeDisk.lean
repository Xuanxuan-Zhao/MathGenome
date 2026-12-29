import Mathlib.Analysis.Complex.CauchyIntegral

open Filter Metric Set Topology

namespace Specs.JointExpansions.AN14

/-- Local form, applicable to every holomorphic representative at a finite
point of the continued chain. The common scale can be chosen arbitrarily small. -/
def escapeDiskType : Prop :=
  ∀ {A B C : ℂ × ℂ → ℂ} {a κ : ℂ},
    AnalyticAt ℂ A (a, κ) → AnalyticAt ℂ B (a, κ) → AnalyticAt ℂ C (a, κ) →
    ∀ ε : ℝ, 0 < ε → ∃ r δ : ℝ, 0 < r ∧ r < ε ∧ 0 < δ ∧
      ∀ c ∈ ball a δ, ∀ y : ℂ → ℂ, AnalyticAt ℂ y c →
        (∀ᶠ x in 𝓝 c, HasDerivAt (deriv y)
          (A (x, y x) * (deriv y x)^2 + B (x, y x) * deriv y x + C (x, y x)) x) →
        ‖y c - κ‖ ≤ r / 4 → 1 ≤ ‖deriv y c‖ →
        ∃ g : ℂ → ℂ, y =ᶠ[𝓝 c] g ∧
          AnalyticOnNhd ℂ g (closedBall c (r / ‖deriv y c‖)) ∧
          ∀ x ∈ sphere c (r / ‖deriv y c‖), r / 2 ≤ ‖g x - κ‖

end Specs.JointExpansions.AN14
