import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingCommon
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingToL1

open Filter
open scoped Topology BigOperators
open OrdinaryV89
open CodingModelSpec CodingObservableSpec CodingCodeSpec CodingTestsSpec
open CodingTableSpec CodingCommonSpec
open CodingMessageSpec (alphabet)

namespace ShiftLimits.Coding.CommonSpec

universe u

/-- The blockwise weighted Cauchy–Schwarz estimate used in §18. -/
def absoluteErrorBound : Prop := CodingToL1Spec.errorBoundStatement.{u}

/-- The same blocks and decoder give an absolute-error code with saving exponent
`min κ (1 / 2)`. -/
def absoluteCodeConversion : Prop := CodingToL1Spec.conversionStatement.{u}

/-- The joint prediction conclusion of Theorem 18.1. The two message bounds record
the bound used in the applications and the stronger one at the end of §24. -/
def predictionConclusion {Ω : Type u} [MeasurableSpace Ω] {M : PrefixModel Ω}
    {length : ℕ → ℕ+} (O : Observable M) (L : ∀ n, Block M (length n))
    (κ : ℝ) (hκ : 0 < κ) (B : ℕ) (E : Finset ℕ) (hE : validDilates E) : Prop :=
  ∃ (n₀ : ℕ) (a : ∀ n, n₀ ≤ n → Table κ (length n).val)
    (g : ∀ n h, Prediction (L n) O B (a n h) hκ) (c C K : ℝ),
    0 < c ∧ 0 < C ∧ 0 < K ∧
    (∀ n h, dyadic (scale (a n h)) ∧
      c * Real.log ((length n : ℕ) : ℝ) ^ 5 ≤ Real.log (scale (a n h) : ℝ) ∧
      Real.log (scale (a n h) : ℝ) ≤ C * Real.log ((length n : ℕ) : ℝ) ^ 5 ∧
      Real.log ((alphabet O (a n h) hκ).card : ℝ) ≤
        K * scale (a n h) * ((length n : ℕ) : ℝ) ^ (-12 : ℝ) ∧
      Real.log ((alphabet O (a n h) hκ).card : ℝ) ≤
        K * scale (a n h) * ((length n : ℕ) : ℝ) ^ (-24 : ℝ)) ∧
    Tendsto (fun n => if h : n₀ ≤ n then
      familyError (L n) O (a n h) B .q 1 (g n h).G +
        ∑ d : ↥E, familyError (L n) O (a n h) B .r ⟨d.val, hE.2 _ d.property⟩ (g n h).G
      else 0) atTop (𝓝 0)

/-- Common prediction from a given absolute-error code for an arbitrary signed
observable in the prefix model. -/
def commonStatement : Prop :=
  ∀ (κ : ℝ) (hκ : 0 < κ), κ < 1 →
    ∀ (B : ℕ), validBase B → ∀ (E : Finset ℕ) (hE : validDilates E),
      ∀ {Ω : Type u} [MeasurableSpace Ω] {M : PrefixModel Ω} {length : ℕ → ℕ+}
        (O : Observable M) (L : ∀ n, Block M (length n)),
        absoluteCode O L κ → predictionConclusion O L κ hκ B E hE

/-- The squared-error input gives the same prediction conclusion via the
absolute-error code at exponent `min κ (1 / 2)`. -/
def commonOfSquaredCodeStatement : Prop :=
  ∀ (κ : ℝ) (B : ℕ), validBase B → ∀ (E : Finset ℕ) (hE : validDilates E),
    ∀ {Ω : Type u} [MeasurableSpace Ω] {M : PrefixModel Ω} {length : ℕ → ℕ+}
      (O : Observable M) (L : ∀ n, Block M (length n)) (h : squaredCode O L κ),
      predictionConclusion O L (min κ (1 / 2)) (lt_min h.1 (by norm_num)) B E hE

end ShiftLimits.Coding.CommonSpec
