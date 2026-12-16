import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Data.Int.Interval

open scoped BigOperators

namespace Specs.ShiftLimits.Classical.Periodic

open _root_.Classical in
/-- The integers of `J` when `J` is contained in `[Y/2, 3Y]`. -/
noncomputable def integerSamples (Y : ℝ) (J : Set ℝ) : Finset ℤ :=
  (Finset.Icc ⌈Y / 2⌉ ⌊3 * Y⌋).filter (fun n : ℤ => (n : ℝ) ∈ J)

/-- Corollary 33.2, with (n^{iv}) written as an exponential. -/
def PeriodicWeights : Prop :=
  ∀ (B₀ α : ℝ), 1 ≤ B₀ → 0 < α → α < 1 →
    ∃ δ K : ℝ, 0 < δ ∧ 0 < K ∧
      ∀ (Y v : ℝ) (r : ℕ) (ξ : ℤ → ℂ) (J : Set ℝ),
        0 < Y → 0 < r → (r : ℝ) ≤ Y ^ (1 / 2 : ℝ) →
        Y ^ α ≤ |v| → |v| ≤ Y ^ B₀ →
        Function.Periodic ξ (r : ℤ) → (∀ n, ‖ξ n‖ ≤ 1) →
        J.OrdConnected → J ⊆ Set.Icc (Y / 2) (3 * Y) →
        ‖∑ n ∈ integerSamples Y J, ξ n * Complex.exp (↑(v * Real.log n) * Complex.I)‖
          ≤ K * Y ^ (1 - δ)

/-- The bounded-variation extension of Corollary 33.2. The bounds are
taken on the sampled integers, in their natural order. -/
def PeriodicWeightsWithVariation : Prop :=
  ∀ (B₀ α : ℝ), 1 ≤ B₀ → 0 < α → α < 1 →
    ∃ δ K : ℝ, 0 < δ ∧ 0 < K ∧
      ∀ (Y v : ℝ) (r : ℕ) (ξ w : ℤ → ℂ) (J : Set ℝ) (S V : ℝ),
        0 < Y → 0 < r → (r : ℝ) ≤ Y ^ (1 / 2 : ℝ) →
        Y ^ α ≤ |v| → |v| ≤ Y ^ B₀ →
        Function.Periodic ξ (r : ℤ) → (∀ n, ‖ξ n‖ ≤ 1) →
        J.OrdConnected → J ⊆ Set.Icc (Y / 2) (3 * Y) →
        0 ≤ S → 0 ≤ V → (∀ n : ℤ, (n : ℝ) ∈ J → ‖w n‖ ≤ S) →
        (∀ p q : ℤ, (p : ℝ) ∈ J → (q : ℝ) ∈ J →
          ∑ n ∈ Finset.Ico p q, ‖w (n + 1) - w n‖ ≤ V) →
        ‖∑ n ∈ integerSamples Y J,
            w n * (ξ n * Complex.exp (↑(v * Real.log n) * Complex.I))‖
          ≤ (S + V) * (K * Y ^ (1 - δ))

end Specs.ShiftLimits.Classical.Periodic
