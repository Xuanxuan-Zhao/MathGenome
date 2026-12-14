import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.PrimeEstimates

namespace LocalUniformity.PositionalMixingSpec

open scoped Classical
universe u

/-- The half-open dyadic prime band. -/
noncomputable def primeBand (T : ℝ) : Finset ℕ :=
  (primesUpTo (2 * T)).filter fun p => T ≤ (p : ℝ) ∧ (p : ℝ) < 2 * T

/-- The ordered quadruples are counted with their position indices and prime labels. -/
noncomputable def closeQuadruples {ι : Type*} (A B : Finset ι) (x : ι → ℝ)
    (T C₀ : ℝ) : Finset ((ι × ι) × (ℕ × ℕ)) :=
  ((A ×ˢ B) ×ˢ (primeBand T ×ˢ primeBand T)).filter fun z =>
    |(z.2.1 : ℝ) * x z.1.1 - (z.2.2 : ℝ) * x z.1.2| ≤ C₀ * T

/-- The positional mixing bound, with constants uniform in the scale and prime band. -/
def mixingStatement : Prop :=
  ∀ Δ : ℝ, 0 < Δ → Δ ≤ WidthSpec.delta →
    ∀ a b C₀ : ℝ, 0 < a → a ≤ b → 0 ≤ C₀ →
      ∃ C : ℝ, 0 < C ∧
        ∀ {ι : Type u} (L A B : Finset ι) (x : ι → ℝ) (N T : ℝ),
          1 ≤ N → 1 ≤ T → A ⊆ L → B ⊆ L →
          (∀ i ∈ L, a * N ≤ x i ∧ x i ≤ b * N) →
          (∀ i ∈ L, ∀ j ∈ L, i ≠ j → 1 ≤ |x i - x j|) →
          let varpi : ℝ := (primeBand T).card
          let κ := Real.log N * T ^ (-WidthSpec.rho0 Δ) +
            T ^ (-(1 / 2 : ℝ)) * Real.log (2 * T) ^ 2
          ((closeQuadruples A B x T C₀).card : ℝ) ≤
            C * varpi ^ 2 * ((A.card : ℝ) * B.card / N +
              κ ^ 2 * Real.sqrt ((A.card : ℝ) * B.card))

end LocalUniformity.PositionalMixingSpec
