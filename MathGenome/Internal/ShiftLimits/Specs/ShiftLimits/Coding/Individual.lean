import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingCommonWeight

/-! Section 23 of the adopted paper. The code, table law, long prefix,
test rows, and information field are shared with OrdinaryV89. -/

namespace ShiftLimits.Coding.IndividualSpec

open Filter MeasureTheory
open OrdinaryV89
open CodingBackgroundSpec CodingCodeSpec CodingModelSpec CodingObservableSpec
open CodingPropagationSpec CodingTableSpec CodingTestsSpec CodingThirdSpec

universe u

/-- The third draw uses the conditional law given the shared information and
the first draw's test-prime phase, retaining the original conditioned pair. -/
def thirdCouplingStatement : Prop := CodingThirdSpec.thirdCouplingStatement.{u}

/-- The original pair has vanishing final-family-weighted discrepancy on
the first draw's test row, in the table and test-prime mean. -/
def firstSecondStatement : Prop := CodingThirdSpec.firstSecondStatement.{u}

/-- The first and third draws have vanishing discrepancy on the test row
both with and without the final-family weight. -/
def firstThirdStatement : Prop := CodingThirdSpec.firstThirdStatement.{u}

/-- Along the code sequence, the first and third draws share the phase of
the dilated test step almost surely for every table and test prime. The
original pair and the pair with the first draw replaced have the same law. -/
def thirdSharesRowStatement : Prop :=
  ∀ (κ : ℝ) (hκ : 0 < κ), κ < 1 → ∀ B : ℕ, validBase B →
    ∀ E : Finset ℕ, validDilates E →
    ∀ {Ω : Type u} [MeasurableSpace Ω] {P : PrefixModel Ω}
      {length : ℕ → ℕ+} (O : Observable P) (L : ∀ n, Block P (length n)),
      absoluteCode O L κ →
    ∀ (A : TestFamily) (d : ℕ+), d.val ∈ testDilates E A →
      ∀ᶠ n in atTop, ∀ (a : Table κ (length n).val)
        (v : ↥(testPrimes B (scale a) A))
        (ν : Measure (Ω × Ω)) (ξ : Measure ((Ω × Ω) × Ω)),
        let p : ℕ+ := ⟨v.val.val, v.val.property.pos⟩
        ThirdCoupling (longMeasure (P := P) a (L n).T) (information O a hκ)
          (samplePhase P.toPrefixData p) ν ξ →
        ξ.map Prod.fst = ν ∧ ξ.map (fun x : (Ω × Ω) × Ω => (x.2, x.1.2)) = ν ∧
          ∀ᵐ x ∂ξ, samplePhase P.toPrefixData (d * p) x.1.1 =
            samplePhase P.toPrefixData (d * p) x.2

/-- One bounded readable word per test row, with error weighted by
`U * (1 + W_A')` for each other family. -/
def individualStatement : Prop := CodingIndividualSpec.individualStatement.{u}

/-- One table choice for all the allowed triples of families and dilates. -/
def selectedStatement : Prop := CodingIndividualSpec.selectedStatement.{u}

/-- One bounded readable word of length `N * P` for the Q and R rows,
with the same word for every allowed dilate. -/
def commonStatement : Prop := CodingCommonWeightSpec.commonStatement.{u}

end ShiftLimits.Coding.IndividualSpec
