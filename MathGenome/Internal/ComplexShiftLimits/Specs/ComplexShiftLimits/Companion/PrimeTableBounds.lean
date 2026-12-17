import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Companion.PrimeTable
import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Coding.Families
import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Coding.AveragedWeights

namespace ComplexShiftLimits.Companion.PrimeTableBoundsSpec

open Filter OrdinaryV89 ShiftLimits.Coding
open CodingModelSpec CodingObservableSpec CodingTableSpec CodingTestsSpec
open CodingSameSpec (RowChoice)
open CodingMessageSpec (alphabet)
open scoped BigOperators

universe u

/-- The two product draws defining the table, and the finite law at each level. -/
def tableLawsStatement : Prop := FamiliesSpec.TableLaws

/-- Each allowed level or test row has a normalized nonnegative law on its draws. -/
def stepLawsStatement : Prop :=
  ∀ κ : ℝ, 0 < κ → κ < 1 → ∀ B : ℕ, validBase B →
    ∀ᶠ N : ℕ in atTop, ∀ (a : Table κ N) {E : Finset ℕ} (r : RowChoice κ E),
      (∀ x : r.Draw B a, 0 ≤ r.mass B a x) ∧ ∑ x : r.Draw B a, r.mass B a x = 1

/-- The table is drawn first, with the prefix cutoff then set by its scale. -/
def longSampleLawStatement : Prop := FamiliesSpec.LongSampleLaw.{u}

/-- The conditional mean of the position is the midpoint on each table atom. -/
def conditionalMeanStatement : Prop := AveragedWeightsSpec.conditionalMeanStatement.{u}

/-- Uniform bounds on the scale, families, and steps for fixed parameters. -/
def familyBoundsStatement : Prop := FamiliesSpec.FamilyBounds

/-- The background determines the slot addresses and leaves the test phases
conditionally product uniform. Every padded message belongs to the fixed alphabet. -/
def initialMessageStatement : Prop := FamiliesSpec.InitialMessage.{u}

/-- The logarithmic size bound has a constant depending only on the observable. -/
def alphabetBoundStatement : Prop :=
  ∀ {Ω : Type u} [MeasurableSpace Ω] {M : PrefixModel Ω} (V : Observable M),
    ∃ C : ℝ, 0 < C ∧ ∀ (κ : ℝ) (hκ : 0 < κ), κ < 1 →
      ∀ᶠ N : ℕ in atTop, ∀ a : Table κ N,
        Real.log ((alphabet V a hκ).card : ℝ) ≤ C * scale a * (N : ℝ) ^ (-24 : ℝ)

end ComplexShiftLimits.Companion.PrimeTableBoundsSpec
