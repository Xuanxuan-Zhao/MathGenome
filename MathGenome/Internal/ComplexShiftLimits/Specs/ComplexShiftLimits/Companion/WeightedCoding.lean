import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Companion.InitialCodeData
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Companion.WeightedCodeData
import Mathlib.Analysis.Real.Sqrt

open MeasureTheory OrdinaryV89
open CodingModelSpec (PrefixModel)
open CodingObservableSpec (Observable)
open CodingSeedSpec (HasSeeds)
open CodingCodeSpec (Block squaredCode absoluteCode absoluteError error blockWeight cutoffMass)

namespace ComplexShiftLimits.Companion.WeightedCodingSpec

universe u

/-- Companion Theorem 3.1. The saving exponent is uniform over the model,
the signed observable and its initial approximations. -/
def weightedStatement : Prop :=
  ∃ κ : ℝ, 0 < κ ∧
    ∀ {Ω : Type u} [MeasurableSpace Ω] {P : PrefixModel Ω} (O : Observable P),
      HasSeeds O →
        ∃ (length : ℕ → ℕ+) (blocks : ∀ j, Block P (length j)), squaredCode O blocks κ

/-- The block weight has the same Haar mass as its valuation cutoff. -/
def weightMassStatement : Prop :=
  ∀ {Ω : Type u} [MeasurableSpace Ω] {P : PrefixModel Ω} {N : ℕ+}
    (D : Block P N), (∫ z, blockWeight D z ∂ProfiniteInt.haar) = cutoffMass D

/-- The weighted absolute error is bounded by the root of the weighted squared error. -/
def absoluteErrorBound : Prop :=
  ∀ {Ω : Type u} [MeasurableSpace Ω] {P : PrefixModel Ω} {N : ℕ+}
    (O : Observable P) (D : Block P N), absoluteError D O ≤ Real.sqrt (error D O 2)

/-- The same blocks give the absolute-error code used for common prediction. -/
def absoluteCodeConversion : Prop :=
  ∀ {Ω : Type u} [MeasurableSpace Ω] {P : PrefixModel Ω} {length : ℕ → ℕ+}
    (O : Observable P) (D : ∀ j, Block P (length j)) (κ : ℝ),
    squaredCode O D κ → absoluteCode O D (min κ (1 / 2))

end ComplexShiftLimits.Companion.WeightedCodingSpec
