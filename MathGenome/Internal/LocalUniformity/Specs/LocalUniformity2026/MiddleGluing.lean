import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.MiddleGluingCoordinates
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Quant

open Filter

namespace LocalUniformity.MiddleGluingSpec

universe u v

/-- Lemma 5.2 for variable controlled models, with the output exponent
fixed independently of the grids, residues and polynomial factors. -/
def preservingMiddleStatement : Prop :=
  ∀ (k j : ℕ), 1 ≤ j →
  ∀ (c d A : ℝ), 0 < c → c ≤ d → 0 < A →
    ∃ C : ℝ, 0 < C ∧
    ∀ {ι : Type} (l : Filter ι) (t h P V : ι → ℝ)
      (M : ι → Model.{u,v} k) (S : ι → Finset ℕ) (r : ι → ℕ → ℕ)
      (g : (x : ι) → ℝ → (M x).group.G)
      (e b ρ : (x : ι) → ℕ → ℝ → (M x).group.G),
      QuantSpec.GrowthRegime l t h P →
      (∀ᶠ x in l, c * (h x * P x ^ j) ≤ V x ∧ V x ≤ d * (h x * P x ^ j)) →
      (∀ᶠ x in l,
        let Q := Real.exp (t x ^ A)
        ((M x).dim : ℝ) ≤ t x ^ A ∧
        (M x).basis.structureConstantsHeightAtMost Q ∧
        (M x).middle.HeightAtMost (M x).basis.basis Q ∧
        (M x).manifold.IsAdapted (g x) ∧
        P x / Q ≤ ((S x).card : ℝ) ∧
        ∀ p ∈ S x,
          p.Prime ∧ P x ≤ (p : ℝ) ∧ (p : ℝ) ≤ 2 * P x ∧
          1 ≤ r x p ∧ r x p ≤ p ∧
          (M x).basis.smoothOn (e x p) (gridInterval (V x / P x)) Q ∧
          (M x).middle.Contains (b x p) ∧
          (M x).basis.denominatorAtMost (ρ x p) Q ∧
          restrictGrid p (r x p) (g x) = e x p * b x p * ρ x p) →
      ∀ᶠ x in l,
        let Q := Real.exp (t x ^ C)
        ∃ (T : Finset ℕ) (g₀ : ℝ → (M x).group.G),
          T ⊆ S x ∧ P x / Q ≤ (T.card : ℝ) ∧ (M x).middle.Contains g₀ ∧
          ∀ p ∈ T, ∃ u σ : ℝ → (M x).group.G,
            (M x).middle.Contains u ∧ (M x).middle.Contains σ ∧
            (M x).basis.smoothOn u (gridInterval (V x / P x)) Q ∧
            (M x).basis.denominatorAtMost σ Q ∧
            b x p = u * restrictGrid p (r x p) g₀ * σ

end LocalUniformity.MiddleGluingSpec
