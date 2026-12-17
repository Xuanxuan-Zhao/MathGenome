import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.DerivativeOne
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace ComplexShiftLimits.DerivativeSpec

open scoped BigOperators

/-- The phase is `D 0`, and `D j` represents its derivative of order `j`
on the interior of the interval. The phase is continuous at included endpoints. -/
def HasPhaseDerivatives (D : ℕ → ℝ → ℝ) (I : Set ℝ) (k : ℕ) : Prop :=
  ContinuousOn (D 0) I ∧
    ∀ j < k, ∀ x ∈ interior I, HasDerivAt (D j) (D (j + 1) x) x

/-- Cancellation uniformly on the integer points of every subinterval.
The finite consecutive set may be empty or a singleton. -/
def cancellation : Prop :=
  ∀ (k : ℕ) (C a : ℝ), 1 ≤ k → 1 ≤ C → 0 < a → a < 1 / 4 →
    ∃ δ K : ℝ, 0 < δ ∧ 0 < K ∧
      ∀ (M lam : ℝ) (I : Set ℝ) (D : ℕ → ℝ → ℝ), 0 < M →
        M ^ (-(k : ℝ) + a) ≤ lam → lam ≤ M ^ (-a) →
        Set.OrdConnected I → (∀ x ∈ I, ∀ y ∈ I, y - x ≤ M) →
        HasPhaseDerivatives D I k →
        (MonotoneOn (D k) (interior I) ∨ AntitoneOn (D k) (interior I)) →
        (∀ x ∈ interior I, lam ≤ |D k x| ∧ |D k x| ≤ C * lam) →
        ∀ s : Finset ℤ, Set.OrdConnected (↑s : Set ℤ) →
          (∀ n ∈ s, (n : ℝ) ∈ I) →
          ‖∑ n ∈ s, Complex.exp ((D 0 (n : ℝ) : ℂ) * Complex.I)‖ ≤ K * M ^ (1 - δ)

end ComplexShiftLimits.DerivativeSpec
