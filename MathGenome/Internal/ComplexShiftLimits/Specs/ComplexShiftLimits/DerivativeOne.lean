import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Int.Interval
import Mathlib.Order.Interval.Set.OrdConnected

namespace ComplexShiftLimits.DerivativeOneSpec

open scoped BigOperators

/-- A real phase on an interval with a monotone derivative of constant sign.
The derivative conditions concern the interior, with continuity at included endpoints. -/
def MonotonePhase (F D : ℝ → ℝ) (I : Set ℝ) (lower upper : ℝ) : Prop :=
  Set.OrdConnected I ∧ ContinuousOn F I ∧
    (∀ x ∈ interior I, HasDerivAt F (D x) x) ∧
    (MonotoneOn D (interior I) ∨ AntitoneOn D (interior I)) ∧
    ((∀ x ∈ interior I, 0 ≤ D x) ∨ (∀ x ∈ interior I, D x ≤ 0)) ∧
    (∀ x ∈ interior I, lower ≤ |D x| ∧ |D x| ≤ upper)

/-- The integers of every subinterval form a consecutive set. The bound also
covers the empty sum and a singleton, including a degenerate phase interval. -/
def sumBound : Prop :=
  ∀ (F D : ℝ → ℝ) (I : Set ℝ) (lower C : ℝ),
    0 < lower → C * lower ≤ 1 → MonotonePhase F D I lower (C * lower) →
    ∀ s : Finset ℤ, Set.OrdConnected (↑s : Set ℤ) →
      (∀ n ∈ s, (n : ℝ) ∈ I) →
      ‖∑ n ∈ s, Complex.exp ((F (n : ℝ) : ℂ) * Complex.I)‖ ≤ max 1 (9 / lower)

/-- The first derivative bound at the small frequency scale, once the upper
comparison constant is at most the square root of the cutoff. -/
def scaledSumBound : Prop :=
  ∀ (F D : ℝ → ℝ) (I : Set ℝ) (N T c C : ℝ),
    0 < N → 1 ≤ T → T ≤ Real.sqrt N → 0 < c → c ≤ C → C ≤ Real.sqrt N →
    MonotonePhase F D I (c * (T / N)) (C * (T / N)) →
    ∀ s : Finset ℤ, Set.OrdConnected (↑s : Set ℤ) →
      (∀ n ∈ s, (n : ℝ) ∈ I) →
      ‖∑ n ∈ s, Complex.exp ((F (n : ℝ) : ℂ) * Complex.I)‖ / N ≤ 9 / (c * T)

end ComplexShiftLimits.DerivativeOneSpec
