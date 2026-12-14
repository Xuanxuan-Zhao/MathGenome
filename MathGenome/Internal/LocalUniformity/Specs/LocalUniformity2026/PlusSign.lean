import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Base

open scoped BigOperators

namespace LocalUniformity.PlusSignSpec

/-- Uniform divergence of the prime sum, with the prime divisors of any
fixed positive integer (m) omitted. Taking (m=1) gives the full sum. -/
def plusSignStatement : Prop :=
  ∀ (Q A : ℝ), 1 ≤ Q → 1 ≤ A → ∀ (m : ℕ), 0 < m →
    ∀ B : ℝ, ∃ X₀ : ℝ, 2 ≤ X₀ ∧ ∀ X : ℝ, X₀ ≤ X →
      ∀ (q : ℕ) [NeZero q], (q : ℝ) ≤ Q →
        ∀ (ξ : DirichletCharacter ℂ q) (u : ℝ), |u| ≤ X ^ A →
          B ≤ ∑ p ∈ (primesUpTo X).filter (fun p => ¬ p ∣ m),
            (1 + (characterTwist ξ u p).re) / (p : ℝ)

end LocalUniformity.PlusSignSpec
