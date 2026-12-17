import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.CTables
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.CRowData
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Companion.FamilySampling

open Filter OrdinaryV89 ComplexShiftLimits.Companion

namespace ArithmeticShiftLaws.CTableEstimatesSpecs

universe u v

/-- Nonemptiness, scale, disjointness (with the first family listed once),
step bounds, first-level row count and coefficient bounds, including the
sharper coefficient bounds for full intervals. -/
def familyBoundsStatement : Prop := ShiftLimits.Coding.FamiliesSpec.FamilyBounds

def conditionalPhasesStatement : Prop := CTablesSpecs.conditionalPhasesStatement.{u}

/-- The fixed alphabet includes an actual blank as well as every letter. -/
def paddedAlphabetLogBoundStatement : Prop :=
  ∀ {Ω : Type u} [MeasurableSpace Ω] {M : CodingModelSpec.PrefixModel Ω}
    (V : CodingObservableSpec.Observable M),
    ∃ C : ℝ, 0 < C ∧ ∀ (κ : ℝ) (hκ : 0 < κ), κ < 1 →
      ∀ᶠ N : ℕ in atTop, ∀ a : CodingTableSpec.Table κ N,
        Real.log ((CTablesSpecs.paddedAlphabetValue V a hκ).card : ℝ) ≤
          C * CodingTableSpec.scale a * (N : ℝ) ^ (-24 : ℝ)

/-- The weight in the averaged-moment theorem is the same normalized
divisibility weight as in the row data, on every nonempty family. -/
def weightEqPrimeWeightStatement : Prop :=
  ∀ (F : Finset Nat.Primes) (hF : F.Nonempty) (z : ProfiniteInt),
    CodingAveragedWeightsSpec.weight F z = CRowDataSpecs.primeWeightValue ℝ F hF z

def blockPrimeCoprimeStatement : Prop := CodingFamilySamplingSpec.coprimeStatement.{u}

def decodedRowSamplingStatement : Prop := ShiftLimits.Coding.FamiliesSpec.DecodedRowSampling.{u,v}

def pairedRowSamplingStatement : Prop := CodingFamilySamplingSpec.pairStatement.{u,v}

def rateTendsToZeroStatement : Prop := FamilySamplingSpec.rateTendsToZeroStatement

def secondMomentStatement : Prop := ShiftLimits.Coding.AveragedWeightsSpec.secondMomentStatement

def sameSampleStatement : Prop := FamilySamplingSpec.sameSampleStatement.{u}

end ArithmeticShiftLaws.CTableEstimatesSpecs
