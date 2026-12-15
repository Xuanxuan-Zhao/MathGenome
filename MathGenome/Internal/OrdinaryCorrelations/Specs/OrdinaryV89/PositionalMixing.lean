import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.KernelDefs
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.PositionalMixing

namespace OrdinaryV89.PositionalMixingSpec

open LocalUniformity.PositionalMixingSpec

universe u

/-- Positional mixing at the fixed exponent of the ordinary prime estimates
(paper §28.2, companion Lemma C.6). -/
def mixingStatement : Prop :=
  ∀ a b C₀ : ℝ, 0 < a → a ≤ b → 0 ≤ C₀ →
    ∃ C : ℝ, 0 < C ∧
      ∀ {ι : Type u} (L A B : Finset ι) (x : ι → ℝ) (N T : ℝ),
        1 ≤ N → 1 ≤ T → A ⊆ L → B ⊆ L →
        (∀ i ∈ L, a * N ≤ x i ∧ x i ≤ b * N) →
        (∀ i ∈ L, ∀ j ∈ L, i ≠ j → 1 ≤ |x i - x j|) →
        let varpi : ℝ := (LocalUniformity.PositionalMixingSpec.primeBand T).card
        let κ := Real.log N * T ^ (-rho0) +
          T ^ (-(1 / 2 : ℝ)) * Real.log (2 * T) ^ 2
        ((closeQuadruples A B x T C₀).card : ℝ) ≤
          C * varpi ^ 2 * ((A.card : ℝ) * B.card / N +
            κ ^ 2 * Real.sqrt ((A.card : ℝ) * B.card))

end OrdinaryV89.PositionalMixingSpec
