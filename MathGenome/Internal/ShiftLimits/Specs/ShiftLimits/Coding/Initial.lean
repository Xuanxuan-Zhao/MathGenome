import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.AffineRecordCode
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingScale

open MeasureTheory

namespace ShiftLimits.Coding.InitialSpec

open OrdinaryV89
open AffineRecords AffineModelSpec CodingModelSpec

/-- Theorem 26.1. A finite-valued real observable in the test field is invariant
under dilation modulo null sets. At every positive change of scale it admits
the initial weighted codes of §10, with all dilation signs equal to one. -/
def initialWeightedCodeStatement : Prop :=
  ∀ {k : ℕ} {v : Factors k} {A : Model v}
    (O : AffineRecordCodeSpec.Observable A) (B : Cutoff),
    (∀ a : ℕ+, ∀ᵐ y ∂AffineFieldsSpec.reference A,
      O.V (A.prefixModel.D a y) = O.V y) ∧
    ∃ (Q : PrefixModel (PositiveRecord k)) (W : CodingObservableSpec.Observable Q),
      CodingScaleSpec.Rescales A.prefixModel Q B.val B.property ∧
      W.V = O.V ∧ (∀ a, W.χ a = 1) ∧ CodingSeedSpec.HasSeeds W

end ShiftLimits.Coding.InitialSpec
