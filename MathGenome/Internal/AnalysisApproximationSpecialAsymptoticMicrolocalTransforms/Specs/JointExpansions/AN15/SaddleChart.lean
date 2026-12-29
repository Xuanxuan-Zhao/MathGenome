import Mathlib.Analysis.Complex.CauchyIntegral

open Filter Topology

namespace Specs.JointExpansions.AN15

/-- The local coordinate for the descending contour, with a free choice of root at the saddle. -/
def saddleChart : Prop :=
  ∀ (U : Set ℂ) (Φ : ℂ → ℂ) (a : ℂ), IsOpen U → a ∈ U →
    DifferentiableOn ℂ Φ U → deriv Φ a = 0 → deriv (deriv Φ) a ≠ 0 →
    ∃ Q : ℂ → ℂ, AnalyticAt ℂ Q a ∧ Q a = deriv (deriv Φ) a ∧
      (∀ᶠ z in 𝓝 a, Q z ≠ 0 ∧ (z ≠ a → Q z = 2 * (Φ z - Φ a) / (z - a)^2)) ∧
      (∃ s : ℂ, s^2 = Q a) ∧
      ∀ s : ℂ, s^2 = Q a → ∃ R Z : ℂ → ℂ,
        let W := fun z => (z - a) * R z
        AnalyticAt ℂ R a ∧ R a = s ∧ (∀ᶠ z in 𝓝 a, R z ^ 2 = Q z) ∧
        AnalyticAt ℂ W a ∧ W a = 0 ∧ deriv W a = s ∧
        AnalyticAt ℂ Z 0 ∧ Z 0 = a ∧ deriv Z 0 = s⁻¹ ∧
        (∀ᶠ z in 𝓝 a, Z (W z) = z) ∧
        (∀ᶠ w in 𝓝 (0 : ℂ), Z w ∈ U ∧ W (Z w) = w ∧ Φ (Z w) - Φ a = w^2 / 2)

end Specs.JointExpansions.AN15
