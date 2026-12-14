import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Quant

open Filter

namespace LocalUniformity.ScalarGluingSpec

/-- Lemma 5.1, uniformly in the admissible data. The input and output
exponents of the temperature bound are fixed independently of that data. -/
def scalarEstimateStatement : Prop :=
  ∀ (i j : ℕ), 1 ≤ i → 1 ≤ j →
  ∀ (c d A : ℝ), 0 < c → c ≤ d → 0 < A →
    ∃ B : ℝ, 0 < B ∧
    ∀ {ι : Type} (l : Filter ι) (t h P V α : ι → ℝ) (S : ι → Finset ℕ),
      QuantSpec.GrowthRegime l t h P →
      (∀ᶠ x in l, c * (h x * P x ^ j) ≤ V x ∧ V x ≤ d * (h x * P x ^ j)) →
      (∀ᶠ x in l, P x / Real.exp (t x ^ A) ≤ ((S x).card : ℝ) ∧
        ∀ p ∈ S x, P x ≤ (p : ℝ) ∧ (p : ℝ) ≤ 2 * P x ∧
          ∃ (a : ℤ) (b : ℕ), 0 < b ∧ (b : ℝ) ≤ Real.exp (t x ^ A) ∧
            |(p : ℝ) ^ i * α x - (a : ℝ) / b| ≤
              Real.exp (t x ^ A) / (V x / P x) ^ i) →
      ∀ᶠ x in l, ∃ (a : ℤ) (b : ℕ), 0 < b ∧ (b : ℝ) ≤ Real.exp (t x ^ B) ∧
        |α x - (a : ℝ) / b| ≤ Real.exp (t x ^ B) / (V x) ^ i

end LocalUniformity.ScalarGluingSpec
