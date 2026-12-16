import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace Specs.ShiftLimits.Classical

open _root_.Classical in
/-- Lemma 33.1. The function `g 0` is the phase and `g j` is its derivative of order
`j` on `I`. Convex subsets of the real line represent intervals with arbitrary endpoints.
The sum is over the integer points of the subinterval `J`. -/
def DerivativeEstimate : Prop :=
  ∀ (k : ℕ), 1 ≤ k → ∀ (a : ℝ), 0 < a → a < 1 / 4 →
    ∃ δ : ℝ, 0 < δ ∧ ∀ C : ℝ, 1 ≤ C →
      ∃ K : ℝ, 0 < K ∧
        ∀ (M Λ : ℝ) (I J : Set ℝ) (g : ℕ → ℝ → ℝ),
          0 < M → Convex ℝ I → (∀ x ∈ I, ∀ y ∈ I, y - x ≤ M) →
          Convex ℝ J → J ⊆ I →
          (∀ j < k, ∀ x ∈ I, HasDerivWithinAt (g j) (g (j + 1) x) I x) →
          (MonotoneOn (g k) I ∨ AntitoneOn (g k) I) →
          M ^ (-(k : ℝ) + a) ≤ Λ → Λ ≤ M ^ (-a) →
          (∀ x ∈ I, Λ ≤ |g k x| ∧ |g k x| ≤ C * Λ) →
          ‖∑ᶠ n : ℤ, if (n : ℝ) ∈ J then Complex.exp ((g 0 n : ℂ) * Complex.I) else 0‖
            ≤ K * M ^ (1 - δ)

end Specs.ShiftLimits.Classical
