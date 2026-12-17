import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Companion.CommonData

open Filter OrdinaryV89
open scoped Topology BigOperators

namespace ComplexShiftLimits.Companion.CommonPredictionSpec

open CodingModelSpec (PrefixModel)
open CodingCodeSpec (Block absoluteCode)
open CodingObservableSpec (Observable)
open CodingTableSpec (Table scale)
open CodingTestsSpec (validBase validDilates dyadic)
open CodingCommonSpec (Prediction familyError)
open CodingMessageSpec (alphabet)

universe u

/-- The common predictor of companion Theorem 11.1. The logarithmic bounds
are on the cardinality of a finite alphabet containing every possible message.
The final limit normalizes that logarithm by the scale divided by its logarithm. -/
def commonStatement : Prop :=
  ∀ (κ : ℝ) (hκ : 0 < κ), κ < 1 → ∀ B : ℕ, validBase B →
    ∀ E : Finset ℕ, ∀ hE : validDilates E,
      ∀ {Ω : Type u} [MeasurableSpace Ω] {M : PrefixModel Ω}
        {length : ℕ → ℕ+} (O : Observable M) (L : ∀ n, Block M (length n)),
        absoluteCode O L κ →
        ∃ (n₀ : ℕ) (a : ∀ n, n₀ ≤ n → Table κ (length n).val)
          (g : ∀ n h, Prediction (L n) O B (a n h) hκ) (c C K : ℝ),
          0 < c ∧ 0 < C ∧ 0 < K ∧
          (∀ n h,
            dyadic (scale (a n h)) ∧
            c * Real.log ((length n : ℕ) : ℝ) ^ 5 ≤ Real.log (scale (a n h) : ℝ) ∧
            Real.log (scale (a n h) : ℝ) ≤ C * Real.log ((length n : ℕ) : ℝ) ^ 5 ∧
            Real.log ((alphabet O (a n h) hκ).card : ℝ) ≤
              K * scale (a n h) * ((length n : ℕ) : ℝ) ^ (-24 : ℝ) ∧
            Real.log ((alphabet O (a n h) hκ).card : ℝ) ≤
              K * scale (a n h) * ((length n : ℕ) : ℝ) ^ (-12 : ℝ)) ∧
          Tendsto (fun n => if h : n₀ ≤ n then
            familyError (L n) O (a n h) B .q 1 (g n h).G +
              ∑ d : ↥E, familyError (L n) O (a n h) B .r ⟨d.val, hE.2 _ d.property⟩
                (g n h).G
            else 0) atTop (𝓝 0) ∧
          Tendsto (fun n => if h : n₀ ≤ n then
            Real.log ((alphabet O (a n h) hκ).card : ℝ) *
              Real.log (scale (a n h) : ℝ) / (scale (a n h) : ℝ)
            else 0) atTop (𝓝 0)

end ComplexShiftLimits.Companion.CommonPredictionSpec
