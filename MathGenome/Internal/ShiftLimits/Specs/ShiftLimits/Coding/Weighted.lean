import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingSeed
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingCode

namespace ShiftLimits.Coding.WeightedSpec

open OrdinaryV89.CodingModelSpec (PrefixModel)
open OrdinaryV89.CodingObservableSpec (Observable)
open OrdinaryV89.CodingSeedSpec (HasSeeds)
open OrdinaryV89.CodingCodeSpec (Block squaredCode)

universe u

/-- Theorem 10.1 of the adopted paper. The saving exponent is uniform in the
model, the observable with prescribed dilation signs, and the initial code data.
Each block has one message and one decoded word for its entire divisor law. -/
def WeightedStatement : Prop :=
  ∃ κ : ℝ, 0 < κ ∧
    ∀ {Ω : Type u} [MeasurableSpace Ω] {P : PrefixModel Ω} (O : Observable P),
      HasSeeds O →
        ∃ (length : ℕ → ℕ+) (blocks : ∀ j, Block P (length j)),
          squaredCode O blocks κ

end ShiftLimits.Coding.WeightedSpec
