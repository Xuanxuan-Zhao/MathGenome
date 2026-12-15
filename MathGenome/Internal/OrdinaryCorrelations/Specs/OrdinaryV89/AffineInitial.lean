import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.AffineRecordCode
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingScale

open MeasureTheory

namespace OrdinaryV89.AffineInitialSpec

open AffineRecords AffineModelSpec AffineFieldsSpec CodingModelSpec CodingScaleSpec

/-- Theorem 18.1. The same finite-valued observable, in the model with prefix
laws (M_{Bt}) and time coordinate (u/B), is invariant under every dilation
and has the initial approximations of §2.2. The prime lower bound in
`HasSeeds` applies to the weight and divisors only. -/
def initialWeightedCodeStatement : Prop :=
  ∀ {k : ℕ} {v : Factors k} {A : Model v}
    (O : AffineRecordCodeSpec.Observable A) (B : Cutoff),
    (∀ a : ℕ+, ∀ᵐ y ∂reference A, O.V (A.prefixModel.D a y) = O.V y) ∧
    ∃ (Q : PrefixModel (PositiveRecord k)) (W : CodingObservableSpec.Observable Q),
      Rescales A.prefixModel Q B.val B.property ∧ W.V = O.V ∧
      (∀ a, W.χ a = 1) ∧ CodingSeedSpec.HasSeeds W

end OrdinaryV89.AffineInitialSpec
