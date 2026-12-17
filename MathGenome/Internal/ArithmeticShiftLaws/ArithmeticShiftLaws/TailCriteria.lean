import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.Core
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.TailCriteria

open MeasureTheory
open scoped BigOperators

namespace ArithmeticShiftLaws

noncomputable section

abbrev truncatedConvolution := @TailCriteriaSpec.truncatedConvolution
abbrev truncationError := @TailCriteriaSpec.truncationError
abbrev absoluteDivisorTail := @TailCriteriaSpec.absoluteDivisorTail
abbrev prefixEventProbability := @TailCriteriaSpec.prefixEventProbability
abbrev TailEventsNegligible := @TailCriteriaSpec.TailEventsNegligible
abbrev TailNegligible := @TailCriteriaSpec.TailNegligible
abbrev AbsoluteTailNegligible := @TailCriteriaSpec.AbsoluteTailNegligible
abbrev rareDivisorDelta := @TailCriteriaSpec.rareDivisorDelta
abbrev PrimeTailCriterion := @TailCriteriaSpec.PrimeTailCriterion

theorem truncationError_eq_sum (J f : ℕ → ℂ) (D n : ℕ) :
    truncationError J f D n =
      ∑ d ∈ n.divisors.filter (D < ·), J d * f (n / d) := by
  have hsplit :
      truncatedConvolution J f D n + (∑ d ∈ n.divisors.filter (D < ·), J d * f (n / d)) =
        dirichletConvolution J f n := by
    simpa only [truncatedConvolution, TailCriteriaSpec.truncatedConvolution,
      dirichletConvolution, CoreSpec.dirichletConvolution, not_le] using
      (Finset.sum_filter_add_sum_filter_not n.divisors (fun d => d ≤ D)
        (fun d => J d * f (n / d)))
  change dirichletConvolution J f n - truncatedConvolution J f D n = _
  rw [← hsplit, add_sub_cancel_left]

/-- One absolute tail bound applies to every input bounded by one. -/
theorem norm_truncationError_le_absoluteDivisorTail (J f : ℕ → ℂ) (D n : ℕ)
    (hf : ∀ m : ℕ, 0 < m → ‖f m‖ ≤ 1) :
    ‖truncationError J f D n‖ ≤ absoluteDivisorTail J D n := by
  rw [truncationError_eq_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d hd => ?_)
  have hdiv := Nat.mem_divisors.mp (Finset.mem_filter.mp hd).1
  have hdle : d ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hdiv.2) hdiv.1
  simpa only [norm_mul, mul_one] using
    mul_le_mul_of_nonneg_left (hf (n / d) (Nat.div_pos hdle
      (Nat.pos_of_dvd_of_pos hdiv.1 (Nat.pos_of_ne_zero hdiv.2)))) (norm_nonneg (J d))

theorem prefixEventProbability_eq_prefixAverage (N : ℕ) (hN : 0 < N) (E : Set ℕ) :
    prefixEventProbability N E = prefixAverage N (E.indicator (1 : ℕ → ℝ)) := by
  rw [prefixAverage_eq_integral N hN, integral_indicator_one MeasurableSet.of_discrete]
  exact dite_eq_left hN

theorem prefixEventProbability_nonneg (N : ℕ) (E : Set ℕ) :
    0 ≤ prefixEventProbability N E := by
  unfold prefixEventProbability TailCriteriaSpec.prefixEventProbability
  split
  · exact measureReal_nonneg
  · exact le_rfl

theorem prefixEventProbability_le_one (N : ℕ) (E : Set ℕ) :
    prefixEventProbability N E ≤ 1 := by
  unfold prefixEventProbability TailCriteriaSpec.prefixEventProbability
  split
  · exact measureReal_le_one
  · exact zero_le_one

theorem prefixEventProbability_mono (N : ℕ) {E F : Set ℕ} (h : E ⊆ F) :
    prefixEventProbability N E ≤ prefixEventProbability N F := by
  unfold prefixEventProbability TailCriteriaSpec.prefixEventProbability
  split
  · exact measureReal_mono h
  · exact le_rfl

end
end ArithmeticShiftLaws
