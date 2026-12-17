import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Companion.PrimeTable
import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Coding.Individual

namespace ComplexShiftLimits.Companion.RowPredictionsSpec

open MeasureTheory
open OrdinaryV89 CodingBackgroundSpec CodingModelSpec CodingObservableSpec
open CodingPropagationSpec CodingTableSpec CodingThirdSpec

universe u

/-- Given the first sample's prime phase and the shared information, draw
from the refined law while retaining the second sample's original law. -/
def thirdCouplingStatement : Prop :=
  ShiftLimits.Coding.IndividualSpec.thirdCouplingStatement.{u}

/-- Both ordered pairs have the same law at every fixed table and cutoff. -/
def thirdPairLawsStatement : Prop :=
  ∀ {Ω : Type u} [MeasurableSpace Ω] {P : PrefixModel Ω}
    {κ : ℝ} (hκ : 0 < κ) {N : ℕ} (O : Observable P) (a : Table κ N)
    (T : Cutoff) (v : Nat.Primes) (ν : Measure (Ω × Ω)) (ξ : Measure ((Ω × Ω) × Ω)),
    ThirdCoupling (longMeasure (P := P) a T) (information O a hκ)
      (samplePhase P.toPrefixData ⟨v.val, v.property.pos⟩) ν ξ →
    ξ.map Prod.fst = ν ∧ ξ.map (fun x : (Ω × Ω) × Ω => (x.2, x.1.2)) = ν

/-- The first and third samples share the phase of the full step `d * v`
almost surely, eventually along the code sequence. -/
def thirdSharesRowStatement : Prop :=
  ShiftLimits.Coding.IndividualSpec.thirdSharesRowStatement.{u}

/-- The first and second samples have vanishing final-family-weighted
discrepancy on the first sample's test rows. -/
def firstSecondStatement : Prop :=
  ShiftLimits.Coding.IndividualSpec.firstSecondStatement.{u}

/-- The first and third samples have vanishing weighted discrepancy on
their shared test rows, with either choice of final-family weight. -/
def firstThirdStatement : Prop :=
  ShiftLimits.Coding.IndividualSpec.firstThirdStatement.{u}

/-- One prediction per test prime and allowed dilate works with the
additional weight of each other family, in the table mean. -/
def individualStatement : Prop :=
  ShiftLimits.Coding.IndividualSpec.individualStatement.{u}

/-- The tables can be fixed simultaneously for all allowed triples. -/
def selectedStatement : Prop :=
  ShiftLimits.Coding.IndividualSpec.selectedStatement.{u}

/-- A single readable, one-bounded word works for Q, R, and all their
allowed dilates on the selected tables. -/
def commonStatement : Prop :=
  ShiftLimits.Coding.IndividualSpec.commonStatement.{u}

end ComplexShiftLimits.Companion.RowPredictionsSpec
