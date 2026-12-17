import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

open MeasureTheory Set
open scoped BigOperators ENNReal

namespace ArithmeticShiftLaws.Specs

/-- A real frequency in the unit interval is a sum of differences of points from
a positive-measure subset of the interval, with length bounded by eight divided
by its Lebesgue measure. -/
def differenceCover : Prop :=
  ∀ E : Set ℝ, MeasurableSet E → E ⊆ Icc (-1) 1 → volume E ≠ 0 →
    ∀ t ∈ Icc (-1 : ℝ) 1,
      ∃ (n : ℕ) (a b : Fin n → ℝ),
        (∀ i, a i ∈ E ∧ b i ∈ E) ∧
        (∑ i, (a i - b i)) = t ∧
        (n : ℝ≥0∞) * volume E ≤ 8

end ArithmeticShiftLaws.Specs
