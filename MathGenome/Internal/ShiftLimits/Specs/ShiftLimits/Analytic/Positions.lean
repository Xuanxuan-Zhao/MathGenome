import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.PositionalMixing
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.CongruenceExpansion
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Gaps

open Filter MeasureTheory Set
open scoped Topology

namespace ShiftLimits.PositionsSpec

universe u

open LocalUniformity.GapsSpec (Positions positionalSum primeSum overlap gapCount)
open LocalUniformity.CongruenceExpansionSpec (recordCount)
open LocalUniformity.GramSpec (primeBand)

/-- The compact frequency support is expressed using angular frequency. -/
def bandlimitedMajorant : Prop :=
  ∀ a b : ℝ, ∃ W : SchwartzMap ℝ ℝ,
    (∀ t, 0 ≤ W t) ∧ (∀ t ∈ Icc a b, 1 ≤ W t) ∧
      tsupport (LocalUniformity.GinvSpec.angularFourier fun t => (W t : ℂ)) ⊆
        Icc (-1 : ℝ) 1

/-- Indices retain multiplicities, and the constant is independent of the interval centre. -/
def positionalMeanSquare : Prop :=
  ∀ a b : ℝ, 0 < a → a ≤ b →
    ∃ C : ℝ, 0 < C ∧
      ∀ {ι : Type u} (s : Finset ι) (x : ι → ℝ) (c : ι → ℂ)
        (N : ℝ) (M : ℕ) (v V : ℝ),
        0 < N → 1 ≤ V →
        (∀ i ∈ s, a * N ≤ x i ∧ x i ≤ b * N) →
        (∀ y : ℝ, (s.filter fun i => x i ∈ Ico y (y + 1)).card ≤ M) →
        (∫ t in Icc (v - V) (v + V),
          ‖∑ i ∈ s, c i * Complex.exp ((t : ℂ) * (Real.log (x i) : ℂ) * Complex.I)‖ ^ 2)
          ≤ C * M * (V + N) * ∑ i ∈ s, ‖c i‖ ^ 2

/-- Section 36.2 uses ρ₀ = 10⁻⁸. -/
noncomputable def kappa (N T : ℝ) : ℝ :=
  Real.log N * T ^ (-(1 / 100000000 : ℝ)) +
    T ^ (-(1 / 2 : ℝ)) * Real.log (2 * T) ^ 2

/-- Positional mixing for the half-open prime band, including bounded scales. -/
def positionalMixing : Prop :=
  ∀ a b C₀ : ℝ, 0 < a → a ≤ b → 0 ≤ C₀ →
    ∃ C : ℝ, 0 < C ∧
      ∀ {ι : Type u} (L A B : Finset ι) (x : ι → ℝ) (N T : ℝ),
        1 ≤ N → 1 ≤ T → A ⊆ L → B ⊆ L →
        (∀ i ∈ L, a * N ≤ x i ∧ x i ≤ b * N) →
        (∀ i ∈ L, ∀ j ∈ L, i ≠ j → 1 ≤ |x i - x j|) →
        let varpi : ℝ := (LocalUniformity.PositionalMixingSpec.primeBand T).card
        ((LocalUniformity.PositionalMixingSpec.closeQuadruples A B x T C₀).card : ℝ) ≤
          C * varpi ^ 2 * ((A.card : ℝ) * B.card / N +
            kappa N T ^ 2 * Real.sqrt ((A.card : ℝ) * B.card))

/-- Ordered close quadruples using the chosen prime-band endpoints. -/
noncomputable def closeQuadruples {ι : Type u} (A B : Finset ι) (x : ι → ℝ)
    (T C₀ : ℝ) (left right : Bool) : Finset ((ι × ι) × (ℕ × ℕ)) := by
  classical
  let P := primeBand T left right
  exact ((A ×ˢ B) ×ˢ (P ×ˢ P)).filter fun z =>
    |(z.2.1 : ℝ) * x z.1.1 - (z.2.2 : ℝ) * x z.1.2| ≤ C₀ * T

/-- Positional mixing uniformly for all four endpoint conventions. -/
def positionalMixingEndpoints : Prop :=
  ∀ a b C₀ : ℝ, 0 < a → a ≤ b → 0 ≤ C₀ →
    ∃ C : ℝ, 0 < C ∧
      ∀ {ι : Type u} (L A B : Finset ι) (x : ι → ℝ) (N T : ℝ),
        1 ≤ N → 1 ≤ T → A ⊆ L → B ⊆ L →
        (∀ i ∈ L, a * N ≤ x i ∧ x i ≤ b * N) →
        (∀ i ∈ L, ∀ j ∈ L, i ≠ j → 1 ≤ |x i - x j|) →
        ∀ left right : Bool,
          let varpi : ℝ := (primeBand T left right).card
          ((closeQuadruples A B x T C₀ left right).card : ℝ) ≤
            C * varpi ^ 2 * ((A.card : ℝ) * B.card / N +
              kappa N T ^ 2 * Real.sqrt ((A.card : ℝ) * B.card))

/-- Congruence expansion for a nonempty, one-separated list with unit labels.
The convergence expresses κ = o((log N)⁻²ᴬ¹). -/
def congruenceExpansion : Prop :=
  ∀ A₁ B a b C₀ : ℝ, 100 ≤ A₁ → 0 ≤ B → 0 < a → a ≤ b → 0 ≤ C₀ →
    ∀ m : ℕ, 1 ≤ m → ∃ C : ℝ, 0 < C ∧
      ∀ (T D : ℝ → ℝ) (n k : ℝ → ℕ)
        (x : (N : ℝ) → Fin (k N) → ℝ)
        (label : (N : ℝ) → Fin (k N) → (ZMod (n N))ˣ),
        (∀ᶠ N in atTop, 2 ≤ T N ∧ 1 ≤ D N ∧ 0 < n N ∧
          (n N : ℝ) ≤ N ^ B ∧ 0 < k N ∧
          (∀ i, a * N ≤ x N i ∧ x N i ≤ b * N) ∧
          (∀ i j, i ≠ j → 1 ≤ |x N i - x N j|)) →
        (∀ ε : ℝ, 0 < ε → ∀ᶠ N in atTop, D N ≤ Real.log N ^ ε) →
        Tendsto (fun N => kappa N (T N) * Real.log N ^ (2 * A₁)) atTop (𝓝 0) →
        ∀ᶠ N in atTop, ∀ left right : Bool,
          (k N : ℝ) * ((primeBand (T N) left right).card : ℝ) ^ 2 / D N ≤
            (recordCount m (n N) (k N) (x N) (label N) (T N) C₀ left right : ℝ) →
          Real.sqrt (n N : ℝ) * N / (k N : ℝ) ≤ C * D N * Real.log N ^ (200 : ℕ)

/-- The power bound on the heights holds on the whole of every window. -/
def translatedWindows : Prop :=
  ∀ (A₁ a b B : ℝ), 100 ≤ A₁ → 0 < a → a ≤ b → 0 ≤ B →
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ → ℝ,
      (∀ᶠ N in atTop, 2 ≤ T N) →
      Tendsto (fun N => kappa N (T N) * Real.log N ^ (2 * A₁)) atTop (𝓝 0) →
      ∀ᶠ N in atTop, ∀ (left right : Bool) (n M : ℕ) (x : Fin n → ℝ) (c : Fin n → ℂ)
        (m : ℕ) (J : Fin m → Set ℝ) (u w : Fin m → ℝ) (V : ℝ),
        Positions a b N M x → (∀ i, ‖c i‖ ≤ 1) → 1 ≤ V →
        (∀ i, Ioo (u i - V) (u i + V) ⊆ J i ∧ J i ⊆ Icc (u i - V) (u i + V) ∧
          J i ⊆ Icc (-(N ^ B)) (N ^ B)) →
        (∀ i, 0 ≤ w i) → (∑ i, w i) = 1 →
        (∑ i, w i * ∫ t in J i, ‖positionalSum x c t * primeSum (T N) left right t‖ ^ 2)
          ≤ C * ((primeBand (T N) left right).card : ℝ) ^ 2 *
            (M * (V + N) * n * Real.log N ^ (-2 * A₁) +
              overlap J w * (n : ℝ) ^ 2 * Real.log N ^ (2 * A₁))

/-- The estimate is uniform in the translation and the polynomially bounded gap width. -/
def smallGaps : Prop :=
  ∀ (A₁ a b B : ℝ), 100 ≤ A₁ → 0 < a → a ≤ b → 0 ≤ B →
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ → ℝ,
      (∀ᶠ N in atTop, 2 ≤ T N) →
      Tendsto (fun N => kappa N (T N) * Real.log N ^ (2 * A₁)) atTop (𝓝 0) →
      ∀ᶠ N in atTop, ∀ (left right : Bool) (n M : ℕ) (x : Fin n → ℝ) (β ε : ℝ),
        Positions a b N M x → N ^ (-B) ≤ ε → ε ≤ 1 →
        (gapCount x (primeBand (T N) left right) β (ε / N) : ℝ)
          ≤ C * ((primeBand (T N) left right).card : ℝ) ^ 2 *
            (M * n * Real.log N ^ (-2 * A₁) +
              (ε / N) * (n : ℝ) ^ 2 * Real.log N ^ (2 * A₁))

end ShiftLimits.PositionsSpec
