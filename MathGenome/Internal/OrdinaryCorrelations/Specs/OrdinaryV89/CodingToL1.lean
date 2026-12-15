import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingCode
import Mathlib.Analysis.Real.Sqrt

open OrdinaryV89.CodingModelSpec (PrefixModel)
open OrdinaryV89.CodingObservableSpec (Observable)
open OrdinaryV89.CodingCodeSpec

namespace OrdinaryV89.CodingToL1Spec

universe u

/-- The absolute error on a block is bounded by the root mean square error. -/
def errorBoundStatement : Prop :=
  ∀ {Ω : Type u} [MeasurableSpace Ω] {P : PrefixModel Ω} {N : ℕ+}
    (O : Observable P) (D : Block P N),
    absoluteError D O ≤ Real.sqrt (error D O 2)

/-- The same blocks and messages satisfy the absolute-error code conditions. -/
def conversionStatement : Prop :=
  ∀ {Ω : Type u} [MeasurableSpace Ω] {P : PrefixModel Ω}
    {length : ℕ → ℕ+} (O : Observable P) (D : ∀ j, Block P (length j)) (κ : ℝ),
    squaredCode O D κ → absoluteCode O D (min κ (1 / 2))

end OrdinaryV89.CodingToL1Spec
