import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.KernelDefs
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Gaps

open Set Filter MeasureTheory
open scoped BigOperators Topology

namespace OrdinaryV89.TranslatedWindowsSpec

open LocalUniformity LocalUniformity.GapsSpec

/-- The translated-window estimate at the adopted width. Each window can use either endpoint convention. The height bound is on the whole window. -/
def translatedWindowsStatement : Prop :=
  ∀ (A₁ L U B : ℝ), 100 ≤ A₁ → 0 < L → L ≤ U → 0 ≤ B →
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ → ℝ,
      (∀ᶠ N in atTop, 2 ≤ T N) →
      Tendsto (fun N => GramSpec.kappa delta0 N (T N) * Real.log N ^ (2 * A₁)) atTop (𝓝 0) →
      ∀ᶠ N in atTop, ∀ (left right : Bool) (n M : ℕ) (x : Fin n → ℝ) (c : Fin n → ℂ)
        (m : ℕ) (J : Fin m → Set ℝ) (u b : Fin m → ℝ) (V₀ : ℝ),
        Positions L U N M x → (∀ v, ‖c v‖ ≤ 1) → 1 ≤ V₀ →
        (∀ i, Ioo (u i - V₀) (u i + V₀) ⊆ J i ∧
          J i ⊆ Icc (u i - V₀) (u i + V₀) ∧ J i ⊆ Icc (-(N ^ B)) (N ^ B)) →
        (∀ i, 0 ≤ b i) → (∑ i, b i) = 1 →
        (∑ i, b i * ∫ t in J i, ‖positionalSum x c t * primeSum (T N) left right t‖ ^ 2)
          ≤ C * ((GramSpec.primeBand (T N) left right).card : ℝ) ^ 2 *
            (M * (V₀ + N) * n * Real.log N ^ (-2 * A₁) +
              overlap J b * (n : ℝ) ^ 2 * Real.log N ^ (2 * A₁))

/-- The small-gap count at the adopted width. The fixed exponent B is from the polynomial lower bound on ε. The constant
and the eventual estimate are uniform in the translated centre β. -/
def smallGapsStatement : Prop :=
  ∀ (A₁ L U B : ℝ), 100 ≤ A₁ → 0 < L → L ≤ U → 0 ≤ B →
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ → ℝ,
      (∀ᶠ N in atTop, 2 ≤ T N) →
      Tendsto (fun N => GramSpec.kappa delta0 N (T N) * Real.log N ^ (2 * A₁)) atTop (𝓝 0) →
      ∀ᶠ N in atTop, ∀ (left right : Bool) (n M : ℕ) (x : Fin n → ℝ) (β ε : ℝ),
        Positions L U N M x → N ^ (-B) ≤ ε → ε ≤ 1 →
        (gapCount x (GramSpec.primeBand (T N) left right) β (ε / N) : ℝ)
          ≤ C * ((GramSpec.primeBand (T N) left right).card : ℝ) ^ 2 *
            (M * n * Real.log N ^ (-2 * A₁) +
              (ε / N) * (n : ℝ) ^ 2 * Real.log N ^ (2 * A₁))

end OrdinaryV89.TranslatedWindowsSpec
