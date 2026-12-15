import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.FirstDifference
import Mathlib.Analysis.SpecialFunctions.Pow.Real

open scoped BigOperators

namespace Specs.OrdinaryV89.PeriodicDerivative

open Specs.OrdinaryV89.FirstDifference

open Classical in
/-- Corollary 25.2. On the indicated interval the integer bases are positive,
and the phase is the positive-real-base power (n^{iv}). -/
def PeriodicDerivativeEstimate : Prop :=
  ∀ (B₀ α : ℝ), 1 ≤ B₀ → 0 < α → α < 1 →
    ∃ δ K : ℝ, 0 < δ ∧ 0 < K ∧
      ∀ (Y v : ℝ) (r : ℕ) (ξ : ℤ → ℂ) (J : Set ℝ),
        0 < r → (r : ℝ) ≤ Y ^ (1 / 2 : ℝ) →
        Y ^ α ≤ |v| → |v| ≤ Y ^ B₀ →
        Function.Periodic ξ (r : ℤ) → (∀ n, ‖ξ n‖ ≤ 1) →
        Convex ℝ J → J ⊆ Set.Icc (Y / 2) (3 * Y) →
        ‖∑ᶠ n : ℤ, if (n : ℝ) ∈ J then ξ n * phase (v * Real.log n) else 0‖
          ≤ K * Y ^ (1 - δ)

open Classical in
/-- The partial summation extension of Corollary 25.2. The bounds (S,V)
control the supremum and total variation of the weight at the sampled integers. -/
def WeightedPeriodicDerivativeEstimate : Prop :=
  ∀ (B₀ α : ℝ), 1 ≤ B₀ → 0 < α → α < 1 →
    ∃ δ K : ℝ, 0 < δ ∧ 0 < K ∧
      ∀ (Y v : ℝ) (r : ℕ) (ξ w : ℤ → ℂ) (J : Set ℝ) (S V : ℝ),
        0 < r → (r : ℝ) ≤ Y ^ (1 / 2 : ℝ) →
        Y ^ α ≤ |v| → |v| ≤ Y ^ B₀ →
        Function.Periodic ξ (r : ℤ) → (∀ n, ‖ξ n‖ ≤ 1) →
        Convex ℝ J → J ⊆ Set.Icc (Y / 2) (3 * Y) →
        0 ≤ S → 0 ≤ V → (∀ n : ℤ, (n : ℝ) ∈ J → ‖w n‖ ≤ S) →
        (∀ p q : ℤ, (p : ℝ) ∈ J → (q : ℝ) ∈ J →
          ∑ n ∈ Finset.Ico p q, ‖w (n + 1) - w n‖ ≤ V) →
        ‖∑ᶠ n : ℤ, if (n : ℝ) ∈ J then
          w n * (ξ n * phase (v * Real.log n)) else 0‖
          ≤ (S + V) * (K * Y ^ (1 - δ))

end Specs.OrdinaryV89.PeriodicDerivative
