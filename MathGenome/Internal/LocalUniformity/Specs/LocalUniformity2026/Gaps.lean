import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Gram
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.PositionalSquare

open Set Filter MeasureTheory
open scoped BigOperators Topology Classical

namespace LocalUniformity.GapsSpec

/-- The list is indexed, so repeated positions retain their multiplicities. -/
def Positions {n : ℕ} (L U N : ℝ) (M : ℕ) (x : Fin n → ℝ) : Prop :=
  (∀ v, L * N ≤ x v ∧ x v ≤ U * N) ∧
  ∀ y : ℝ, (Finset.univ.filter fun v => x v ∈ Ico y (y + 1)).card ≤ M

noncomputable def phase (t w : ℝ) : ℂ :=
  Complex.exp ((t : ℂ) * (w : ℂ) * Complex.I)

noncomputable def positionalSum {n : ℕ} (x : Fin n → ℝ) (c : Fin n → ℂ) (t : ℝ) : ℂ :=
  ∑ v, c v * phase t (Real.log (x v))

noncomputable def primeSum (T : ℝ) (left right : Bool) (t : ℝ) : ℂ :=
  ∑ p ∈ GramSpec.primeBand T left right, GramSpec.twist p t

noncomputable def overlap {m : ℕ} (J : Fin m → Set ℝ) (b : Fin m → ℝ) : ℝ :=
  ⨆ t : ℝ, ∑ i, (J i).indicator (fun _ => b i) t

/-- Each window can use either endpoint convention. The height bound is on the whole window. -/
def translatedWindowsStatement : Prop :=
  ∀ (Δ A₁ L U B : ℝ), 0 < Δ → Δ ≤ WidthSpec.delta →
    100 ≤ A₁ → 0 < L → L ≤ U → 0 ≤ B →
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ → ℝ,
      (∀ᶠ N in atTop, 2 ≤ T N) →
      Tendsto (fun N => GramSpec.kappa Δ N (T N) * Real.log N ^ (2 * A₁)) atTop (𝓝 0) →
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

noncomputable def gapCount {n : ℕ} (x : Fin n → ℝ)
    (P : Finset ℕ) (β δ : ℝ) : ℕ :=
  (((Finset.univ : Finset (Fin n)).product (Finset.univ : Finset (Fin n))).product
      (P.product P) |>.filter fun ((v, w), (p, q)) =>
        |Real.log ((p : ℝ) * x v / ((q : ℝ) * x w)) - β| ≤ δ).card

/-- The fixed exponent B is from the polynomial lower bound on ε. The constant
and the eventual estimate are uniform in the translated centre β. -/
def smallGapsStatement : Prop :=
  ∀ (Δ A₁ L U B : ℝ), 0 < Δ → Δ ≤ WidthSpec.delta →
    100 ≤ A₁ → 0 < L → L ≤ U → 0 ≤ B →
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ → ℝ,
      (∀ᶠ N in atTop, 2 ≤ T N) →
      Tendsto (fun N => GramSpec.kappa Δ N (T N) * Real.log N ^ (2 * A₁)) atTop (𝓝 0) →
      ∀ᶠ N in atTop, ∀ (left right : Bool) (n M : ℕ) (x : Fin n → ℝ) (β ε : ℝ),
        Positions L U N M x → N ^ (-B) ≤ ε → ε ≤ 1 →
        (gapCount x (GramSpec.primeBand (T N) left right) β (ε / N) : ℝ)
          ≤ C * ((GramSpec.primeBand (T N) left right).card : ℝ) ^ 2 *
            (M * n * Real.log N ^ (-2 * A₁) +
              (ε / N) * (n : ℝ) ^ 2 * Real.log N ^ (2 * A₁))

end LocalUniformity.GapsSpec
