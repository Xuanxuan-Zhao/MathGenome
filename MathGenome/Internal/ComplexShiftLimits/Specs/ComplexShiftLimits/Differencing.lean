import Mathlib.Analysis.Complex.Norm
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Int.Interval

open scoped BigOperators

namespace Specs.ComplexShiftLimits

/-- Differencing on a finite integer interval with the enlarged support factor.
The positive shifts run from 1 through (H-1). -/
def differencingWithEndpoints : Prop :=
  ∀ (a b : ℤ) (H : ℕ) (z : ℤ → ℂ), 0 < H →
    (∀ n, ‖z n‖ ≤ 1) →
    (∀ n, n ∉ Finset.Icc a b → z n = 0) →
    let S := Finset.Icc a b
    let N := (S.card : ℝ)
    ‖∑ n ∈ S, z n‖ ^ 2 ≤
      (N + H) / (H : ℝ) *
        (N + 2 * ∑ h ∈ Finset.Ioo (0 : ℤ) (H : ℤ),
          ‖∑ n ∈ S, z (n + h) * star (z n)‖)

/-- The normalized estimate at paper.tex 948–950, with an absolute constant.
The summation interval consists of the integers in the real interval `[a,b]`. -/
def differencing : Prop :=
  ∀ (a b M : ℝ) (H : ℕ) (z : ℤ → ℂ), b - a ≤ M → 0 < H → (H : ℝ) ≤ M →
    (∀ n, ‖z n‖ ≤ 1) →
    (∀ n : ℤ, ¬ (a ≤ (n : ℝ) ∧ (n : ℝ) ≤ b) → z n = 0) →
    let S := Finset.Icc ⌈a⌉ ⌊b⌋
    ‖∑ n ∈ S, z n‖ ^ 2 / M ^ 2 ≤
      6 * (1 / (H : ℝ) + (∑ h ∈ Finset.Ioo (0 : ℤ) (H : ℤ),
        ‖∑ n ∈ S, z (n + h) * star (z n)‖) / ((H : ℝ) * M))

end Specs.ComplexShiftLimits
