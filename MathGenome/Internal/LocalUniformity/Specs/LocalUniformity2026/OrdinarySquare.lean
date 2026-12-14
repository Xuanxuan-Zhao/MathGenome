import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Base
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

open MeasureTheory Set
open scoped BigOperators

namespace LocalUniformity.OrdinarySquareSpec

/-- The translated mean square of an ordinary Dirichlet polynomial. -/
def meanSquareStatement : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (a : ArithmeticSequence) (u T M : ℝ), 0 < T → 0 < M →
      (∫ t in Icc (u - T) (u + T),
        ‖∑ n ∈ initialSegment ⌊M⌋₊, a n * archimedeanTwist (-t) n‖ ^ 2)
      ≤ C * (T + M) * ∑ n ∈ initialSegment ⌊M⌋₊, ‖a n‖ ^ 2

/-- The finite set contains the support of the weights on positive integers.
The row sum keeps exactly the indices in the indicated logarithmic window. -/
def weightedRowStatement : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (s : Finset ℕ) (a : ArithmeticSequence) (w : ℕ → ℝ) (u T : ℝ),
      (∀ n ∈ s, 0 < n) → (∀ n ∈ s, 0 ≤ w n) → 1 ≤ T →
      (∫ t in Icc (u - T) (u + T),
        ‖∑ n ∈ s, a n * (w n : ℂ) * archimedeanTwist (-t) n‖ ^ 2)
      ≤ C * T * ∑ m ∈ s, ‖a m‖ ^ 2 * w m *
        ∑ n ∈ s.filter (fun n : ℕ => |Real.log ((n : ℝ) / (m : ℝ))| ≤ 2 / T), w n

end LocalUniformity.OrdinarySquareSpec
