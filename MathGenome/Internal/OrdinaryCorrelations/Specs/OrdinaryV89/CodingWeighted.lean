import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingSeed
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingCode

namespace OrdinaryV89.CodingWeightedSpec

open CodingModelSpec CodingObservableSpec CodingSeedSpec CodingCodeSpec

universe v

/-- The weighted coding theorem, with an absolute entropy saving exponent and
one common message and reconstruction word for the entire divisor law. -/
def WeightedStatement : Prop :=
  ∃ κ : ℝ, 0 < κ ∧
    ∀ {Ω : Type v} [MeasurableSpace Ω] {P : PrefixModel Ω} (O : Observable P),
      HasSeeds O →
      ∃ (length : ℕ → ℕ+) (D : ∀ j, Block P (length j)), squaredCode O D κ

end OrdinaryV89.CodingWeightedSpec
