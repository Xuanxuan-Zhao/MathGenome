import Mathlib.Basic.Real.Basic

namespace Geo05.Specs

/-- Uniform bound for the dyadic numerical estimates in the Morse argument. -/
def morseUniformType : Prop :=
  ∀ δ L ε : ℝ, 0 ≤ δ → 1 ≤ L → 0 ≤ ε →
    ∃ D₀ : ℝ, 0 ≤ D₀ ∧ ∀ D : ℝ, 0 ≤ D →
      (D ≤ 2 * δ + 1 ∨
        ∀ k : ℕ, L * (6 * D + 2 + ε) ≤ (2 : ℝ) ^ k →
          D ≤ L + ε + ((k : ℝ) + 2) * δ) →
      D ≤ D₀

end Geo05.Specs
