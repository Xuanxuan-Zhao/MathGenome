import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Companion.PrimeTable
import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Coding.Propagation

open Filter MeasureTheory
open scoped Topology

namespace ComplexShiftLimits.Companion.LevelPropagationSpec

open OrdinaryV89
open CodingCodeSpec (Block absoluteCode)
open CodingModelSpec (PrefixModel)
open CodingObservableSpec (Observable)
open CodingPropagationSpec (TableCoupling levelGap lastLevel)
open CodingTableSpec (Table tableAverage)
open CodingTestsSpec (validBase validDilates)
open ShiftLimits.Coding

noncomputable section

universe u

abbrev deltaType := type_of% @CodingPropagationSpec.delta
/-- The absolute discrepancy of the two actual letters at the same position. -/
def deltaValue : deltaType := @CodingPropagationSpec.delta

abbrev rowGapType := type_of% @CodingPropagationSpec.rowGap
/-- The row average of the coding weight times the discrepancy, with an extra
weight evaluated at the profinite position of the first sample. -/
def rowGapValue : rowGapType := @CodingPropagationSpec.rowGap

abbrev levelGapType := type_of% @CodingPropagationSpec.levelGap
/-- The mean row discrepancy over level draws and the fixed-table pair law.
With extra weight one this is the companion's `d_j`. -/
def levelGapValue : levelGapType := @CodingPropagationSpec.levelGap

/-- The fixed-table coupling is the conditional product over the initial
information and the message of true first-level letters. -/
def couplingStatement : Prop := PropagationSpec.couplingStatement.{u}

/-- The coupling has the two prescribed long-prefix marginals and shares the
conditioning information, the internal phases, the coding weight and the message. -/
def sharingStatement : Prop := PropagationSpec.sharingStatement.{u}

/-- At sufficiently large lengths every level step has a shared phase. -/
def levelPhasesStatement : Prop := PropagationSpec.levelPhasesStatement.{u}

/-- The unweighted gap at the first level is zero at sufficiently large lengths. -/
def firstStatement : Prop := PropagationSpec.firstStatement.{u}

/-- The adjacent-level intersection identity with weights
`W_{D_j}` and `W_{D_{j-1}} W_{A_j}`. -/
def intersectionStatement : Prop := PropagationSpec.intersectionStatement.{u}

/-- The table mean of the absolute difference of adjacent gaps tends to zero. -/
def consecutiveStatement : Prop := PropagationSpec.consecutiveStatement.{u}

/-- The table mean of `d_h` tends to zero. -/
def finalStatement : Prop :=
  ∀ (κ : ℝ) (hκ : 0 < κ), κ < 1 → ∀ B : ℕ, validBase B →
    ∀ E : Finset ℕ, validDilates E →
    ∀ {Ω : Type u} [MeasurableSpace Ω] {P : PrefixModel Ω}
    {length : ℕ → ℕ+} (O : Observable P) (L : ∀ n, Block P (length n)),
    absoluteCode O L κ →
    ∀ ν : ∀ n, Table κ (length n).val → Measure (Ω × Ω),
    (∀ n a, TableCoupling O a hκ (L n).T (ν n a)) →
    Tendsto (fun n => tableAverage fun a : Table κ (length n).val =>
      levelGap (L n) O a (ν n a) (lastLevel hκ) (fun _ => 1)) atTop (𝓝 0)

/-- For each of the three test families the final-prime average still tends to
zero with its extra weight evaluated at the first sample's profinite position. -/
def weightedFinalStatement : Prop := PropagationSpec.weightedFinalStatement.{u}

end

end ComplexShiftLimits.Companion.LevelPropagationSpec
