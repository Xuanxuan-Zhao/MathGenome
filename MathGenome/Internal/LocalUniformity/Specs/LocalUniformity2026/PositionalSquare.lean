import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Ginv

open MeasureTheory Set
open scoped BigOperators

namespace LocalUniformity.PositionalSquareSpec

universe u

/-- The majorant is real valued. The Fourier transform uses angular frequency. -/
def majorantStatement : Prop :=
  ∀ a b : ℝ, ∃ W : SchwartzMap ℝ ℝ,
    (∀ t, 0 ≤ W t) ∧ (∀ t ∈ Icc a b, 1 ≤ W t) ∧
      tsupport (GinvSpec.angularFourier fun t => (W t : ℂ)) ⊆ Icc (-1 : ℝ) 1

/-- A finite indexed family allows several indices at the same position. -/
def meanSquareStatement : Prop :=
  ∀ A B : ℝ, 0 < A → A ≤ B →
    ∃ C : ℝ, 0 < C ∧
      ∀ {ι : Type u} (s : Finset ι) (x : ι → ℝ) (c : ι → ℂ)
        (N : ℝ) (M₀ : ℕ) (v T : ℝ),
        0 < N → 1 ≤ T →
        (∀ i ∈ s, A * N ≤ x i ∧ x i ≤ B * N) →
        (∀ y : ℝ, ((s.filter fun i => x i ∈ Ico y (y + 1)).card : ℕ) ≤ M₀) →
        (∫ t in Icc (v - T) (v + T),
          ‖∑ i ∈ s, c i * Complex.exp ((t : ℂ) * (Real.log (x i) : ℂ) * Complex.I)‖ ^ 2)
          ≤ C * M₀ * (T + N) * ∑ i ∈ s, ‖c i‖ ^ 2

end LocalUniformity.PositionalSquareSpec
