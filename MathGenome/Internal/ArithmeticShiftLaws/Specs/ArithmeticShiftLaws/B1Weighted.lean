import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.BCodingData
import Mathlib.Analysis.Real.Sqrt

open MeasureTheory

namespace ArithmeticShiftLaws.B1WeightedSpecs

open BPrefixModelSpecs (prefixModelValue observableValue)
open BCodingDataSpecs (hasSeedsValue blockValue squaredCodeValue absoluteCodeValue
  blockWeightValue cutoffMassValue absoluteErrorValue blockErrorValue)

universe u

/-- Weighted coding with a single absolute saving exponent. The squared and
absolute losses use the same sequence of blocks. -/
def weightedStatement : Prop :=
  ∃ κ : ℝ, 0 < κ ∧
    ∀ {Ω : Type u} [MeasurableSpace Ω] {P : prefixModelValue Ω}
      (O : observableValue P), hasSeedsValue O →
      ∃ (length : ℕ → ℕ+) (D : ∀ j, blockValue P (length j)),
        squaredCodeValue O D κ ∧ absoluteCodeValue O D (min κ (1 / 2))

/-- The divisor mixture preserves the Haar mass of the valuation cutoff. -/
def weightMassStatement : Prop :=
  ∀ {Ω : Type u} [MeasurableSpace Ω] {P : prefixModelValue Ω} {N : ℕ+}
    (D : blockValue P N),
    (∫ z, blockWeightValue D z ∂ResidueSpecs.haarValue) = cutoffMassValue D

/-- The weighted absolute loss is bounded by the root of the squared loss. -/
def absoluteErrorBound : Prop :=
  ∀ {Ω : Type u} [MeasurableSpace Ω] {P : prefixModelValue Ω} {N : ℕ+}
    (O : observableValue P) (D : blockValue P N),
    absoluteErrorValue D O ≤ Real.sqrt (blockErrorValue D O 2)

end ArithmeticShiftLaws.B1WeightedSpecs
