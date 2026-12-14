import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.InvGraph

namespace LocalUniformity.LinearizationSpec

open InvSizeSpec

/-- Lemma P.1. The exponent in the common size convention may increase from
the input density to the output density. The frequencies are shared by all
coordinates and each stays in its own fixed interval on the retained set. -/
def linearizationStatement : Prop :=
  ∀ Cdim Cin : ℕ, ∃ Cout : ℕ,
    ∀ (A : ℝ) (N d : ℕ), 2 ≤ A → LongEnough A Cout N →
      ControlledCount A Cdim d →
      ∀ (H : Fin 4 → Finset ℕ) (f : Fin 4 → ℕ → Fin d → ℝ) (ε : Fin d → ℝ),
        (∀ j, H j ⊆ initialSegment N) → (∀ i, 0 < ε i) →
        (N : ℝ)^3 / Q A Cin ≤ (InvGraphSpec.approximateQuadruples H f ε).card →
        ∃ (H' : Finset ℕ) (m : ℕ) (β : Fin m → ℝ) (b : Fin d → ℝ)
          (a : Fin m → Fin d → ℝ) (E : ℕ → Fin d → ℝ) (l u : Fin m → ℝ),
          H' ⊆ H 0 ∧ (N : ℝ) / Q A Cout ≤ (H'.card : ℝ) ∧
          ControlledCount A Cout m ∧
          (∀ j, 0 ≤ l j ∧ l j < u j ∧ u j ≤ 1 ∧ u j - l j ≤ 1 / 20) ∧
          ∀ h ∈ H',
            (∀ j, Int.fract (β j * (h : ℝ)) ∈ Set.Ico (l j) (u j)) ∧
            ∀ i, f 0 h i = b i + ∑ j, a j i * Int.fract (β j * (h : ℝ)) + E h i ∧
              |E h i| ≤ ε i

end LocalUniformity.LinearizationSpec
