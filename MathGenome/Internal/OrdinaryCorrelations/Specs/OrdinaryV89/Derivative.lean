import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.FirstDifference
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace Specs.OrdinaryV89.Derivative

open Specs.OrdinaryV89.FirstDifference

open Classical in
/-- Successive ordinary derivatives on an interval, starting with the phase at index zero.
Within derivatives allow arbitrary real endpoint conventions. -/
def DerivativeEstimate : Prop :=
  ∀ (k : ℕ), 1 ≤ k → ∀ (a : ℝ), 0 < a → a < 1 / 4 →
    ∃ δ : ℝ, 0 < δ ∧ ∀ C : ℝ, 1 ≤ C →
      ∃ K : ℝ, 0 < K ∧
        ∀ (M l : ℝ) (I J : Set ℝ) (g : ℕ → ℝ → ℝ),
          0 < M → Convex ℝ I → (∀ x ∈ I, ∀ y ∈ I, y - x ≤ M) →
          Convex ℝ J → J ⊆ I →
          (∀ j < k, ∀ x ∈ I, HasDerivWithinAt (g j) (g (j + 1) x) I x) →
          (MonotoneOn (g k) I ∨ AntitoneOn (g k) I) →
          M ^ (-(k : ℝ) + a) ≤ l → l ≤ M ^ (-a) →
          (∀ x ∈ I, l ≤ |g k x| ∧ |g k x| ≤ C * l) →
          ‖∑ᶠ n : ℤ, if (n : ℝ) ∈ J then phase (g 0 n) else 0‖ ≤ K * M ^ (1 - δ)

end Specs.OrdinaryV89.Derivative
