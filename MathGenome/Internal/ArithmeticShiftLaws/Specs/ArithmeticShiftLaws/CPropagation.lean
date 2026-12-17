import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.CRowData
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.CTables
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Companion.LevelPropagation

open Filter MeasureTheory OrdinaryV89
open scoped BigOperators Topology

namespace ArithmeticShiftLaws.CPropagationSpecs

open CodingModelSpec (PrefixModel)
open CodingObservableSpec (Observable)
open CodingTableSpec (Table LevelDraw)
open CodingPropagationSpec (TableCoupling)
open ComplexShiftLimits.Companion

noncomputable section

universe u

abbrev deltaType := LevelPropagationSpec.deltaType

/-- Absolute difference of the two original letters at the same position. -/
def deltaValue : deltaType := fun O l x i =>
  |CodingObservableSpec.word O l x.1 i - CodingObservableSpec.word O l x.2 i|

abbrev rowGapType := LevelPropagationSpec.rowGapType

/-- The normalized row discrepancy with both weights evaluated on the first draw. -/
def rowGapValue : rowGapType := fun {_} {_} {P} {N} L O p s W x =>
  letI : NeZero s.val := ⟨s.ne_zero⟩
  letI : NeZero (N.val * p.val) := ⟨Nat.mul_ne_zero N.ne_zero p.ne_zero⟩
  CRowDataSpecs.rowAverageValue ℝ (N.val * p.val) s.val (P.z x.1) fun i =>
    let z := P.z x.1 + (i.val : ProfiniteInt)
    BCodingDataSpecs.blockWeightValue L z * W z * deltaValue O (N.val * p.val) x i

abbrev levelGapType := LevelPropagationSpec.levelGapType

/-- Integrate against the fixed-table pair law, then average over the prime draws
generating the step. The manuscript's `d_j` uses `W = 1`. -/
def levelGapValue : levelGapType := fun {_} {_} {P} {N} L O {κ} a ν j W =>
  let p : ℕ+ := ⟨CTablesSpecs.scaleValue a, by
    change 0 < CodingTableSpec.scale a
    unfold CodingTableSpec.scale
    positivity⟩
  ∑ s : LevelDraw a j, CTablesSpecs.levelMassValue a j s *
    (∫ x, rowGapValue L O p (CTablesSpecs.stepPNatValue s) W x ∂ν)

def couplingStatement : Prop := LevelPropagationSpec.couplingStatement.{u}
def sharingStatement : Prop := LevelPropagationSpec.sharingStatement.{u}
def levelPhasesStatement : Prop := LevelPropagationSpec.levelPhasesStatement.{u}
def firstStatement : Prop := LevelPropagationSpec.firstStatement.{u}
def intersectionStatement : Prop := LevelPropagationSpec.intersectionStatement.{u}
def consecutiveStatement : Prop := LevelPropagationSpec.consecutiveStatement.{u}
def finalStatement : Prop := LevelPropagationSpec.finalStatement.{u}
def weightedFinalStatement : Prop := LevelPropagationSpec.weightedFinalStatement.{u}

/-- At admissible large lengths the canonical pair law is exactly the
conditional product over the prior, internal phases and literal padded message. -/
def paddedCouplingIffStatement : Prop :=
  ∀ (κ : ℝ) (hκ : 0 < κ), κ < 1 → ∀ B : ℕ, CTablesSpecs.validBaseValue B →
    ∀ᶠ N : ℕ in atTop,
      ∀ {Ω : Type u} [MeasurableSpace Ω] {P : PrefixModel Ω}
        (O : Observable P) (a : Table κ N) (T : CodingModelSpec.Cutoff)
        (ν : Measure (Ω × Ω)),
        TableCoupling O a hκ T ν ↔
          CTablesSpecs.ConditionalPairValue (CTablesSpecs.longMeasureValue (P := P) a T)
            (CTablesSpecs.paddedInformationValue O a hκ) ν

/-- The actual padded message, including the blank slots, agrees almost surely. -/
def paddedMessageSharedStatement : Prop :=
  ∀ (κ : ℝ) (hκ : 0 < κ), κ < 1 → ∀ B : ℕ, CTablesSpecs.validBaseValue B →
    ∀ᶠ N : ℕ in atTop,
      ∀ {Ω : Type u} [MeasurableSpace Ω] {P : PrefixModel Ω}
        (N' : ℕ+) (_ : N'.val = N) (L : CodingCodeSpec.Block P N')
        (O : Observable P) (a : Table κ N'.val) (ν : Measure (Ω × Ω)),
        TableCoupling O a hκ L.T ν →
          ∀ᵐ x ∂ν, CTablesSpecs.paddedMessageValue O a hκ x.1 =
            CTablesSpecs.paddedMessageValue O a hκ x.2

end

end ArithmeticShiftLaws.CPropagationSpecs
