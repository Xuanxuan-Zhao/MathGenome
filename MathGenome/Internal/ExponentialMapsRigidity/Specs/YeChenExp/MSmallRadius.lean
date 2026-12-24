import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MVanishingData

open Filter
open scoped ENNReal Topology

namespace Specs.YeChenExp.MSmallRadius

open CPuzzleDef CWidthDef

/-- The length diverges and the central radii are comparable to the scale,
uniformly at positive lags of relative width at most one (§15.1). -/
def small_width_radius_type : Prop :=
  ∀ (c : ℂ) (μ : ℂ → ℂ) (Γ : Set ℂ) (U : Limits.FreeUltrafilter)
    (r : ℕ → ℝ) (m : ℕ) (x : ℕ → ℂ) (q : ℕ → ℕ) (ζ : ℂ),
    MVanishingData.VanishingWidthHistory c μ Γ U r m x q ζ →
    Tendsto q (Limits.freeFilter U) atTop ∧
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧
      ∀ᶠ n in Limits.freeFilter U, ∀ i : ℕ, 1 ≤ i → i ≤ q n →
        relativeWidth c Γ (x n) (q n) m i ≤ 1 →
        a * r n ≤ centralRadius c Γ (m + i) ∧
        centralRadius c Γ (m + i) ≤ b * r n

/-- The comparison coefficients are common across histories with the same map,
boundary, base depth, positive lower bounds and bound on the limiting terminal
modulus. The eventual lag estimates can start at different indices. -/
def small_width_radius_uniform_type : Prop :=
  ∀ (c : ℂ) (μ : ℂ → ℂ) (Γ : Set ℂ) (m : ℕ) (c₁ c₂ Z : ℝ),
    MRegime.MRegime c μ → PuzzleBoundary c Γ → 0 < c₁ → 0 < c₂ →
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧
      ∀ (U : Limits.FreeUltrafilter) (r : ℕ → ℝ) (x : ℕ → ℂ) (q : ℕ → ℕ) (ζ : ℂ),
        Scales.IsScale U r → ζ ≠ 0 → ‖ζ‖ ≤ Z →
        (∀ᶠ n in Limits.freeFilter U, 1 ≤ q n) →
        Tendsto (fun n => lagPoint c (x n) (q n) 0 / (r n : ℂ)) (Limits.freeFilter U) (𝓝 ζ) →
        (∀ᶠ n in Limits.freeFilter U, ∀ i : ℕ, 1 ≤ i → i < q n →
          c₁ * r n ≤ ‖lagPoint c (x n) (q n) i‖) →
        (∀ᶠ n in Limits.freeFilter U, ENNReal.ofReal (c₂ * r n) ≤ Exp.b c (q n)) →
        Tendsto (fun n => relativeWidth c Γ (x n) (q n) m (q n)) (Limits.freeFilter U) (𝓝 0) →
        Tendsto q (Limits.freeFilter U) atTop ∧
        ∀ᶠ n in Limits.freeFilter U, ∀ i : ℕ, 1 ≤ i → i ≤ q n →
          relativeWidth c Γ (x n) (q n) m i ≤ 1 →
          a * r n ≤ centralRadius c Γ (m + i) ∧
          centralRadius c Γ (m + i) ≤ b * r n

end Specs.YeChenExp.MSmallRadius
