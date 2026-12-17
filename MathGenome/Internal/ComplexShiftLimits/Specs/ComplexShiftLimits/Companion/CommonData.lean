import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Companion.WeightedCodeData
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingCommon

open MeasureTheory OrdinaryV89
open scoped BigOperators


namespace ComplexShiftLimits.Companion.CommonDataSpec

noncomputable section
universe u

abbrev testFamilyType := Type
def testFamilyValue : testFamilyType := OrdinaryV89.TestFamily

abbrev phaseType := CodingRowsSpec.phaseType
def phaseValue : phaseType := @CodingRowsSpec.phase
abbrev rowIndicesType := CodingRowsSpec.rowIndicesType
def rowIndicesValue : rowIndicesType := @CodingRowsSpec.rowIndices
abbrev phaseIndicesType := CodingRowsSpec.phaseIndicesType
def phaseIndicesValue : phaseIndicesType := @CodingRowsSpec.phaseIndices
abbrev rowAverageType := CodingRowsSpec.rowAverageType
def rowAverageValue : rowAverageType := @CodingRowsSpec.rowAverage
abbrev phaseAverageType := CodingRowsSpec.phaseAverageType
def phaseAverageValue : phaseAverageType := @CodingRowsSpec.phaseAverage
abbrev intervalAverageType := CodingRowsSpec.intervalAverageType
def intervalAverageValue : intervalAverageType := @CodingRowsSpec.intervalAverage
abbrev divisibilityWeightType := CodingRowsSpec.divisibilityWeightType
def divisibilityWeightValue : divisibilityWeightType := @CodingRowsSpec.divisibilityWeight
abbrev primeWeightType := CodingRowsSpec.primeWeightType
def primeWeightValue : primeWeightType := @CodingRowsSpec.primeWeight

abbrev dyadicType := CodingTestsSpec.dyadicType
def dyadicValue : dyadicType := @CodingTestsSpec.dyadic
abbrev validBaseType := CodingTestsSpec.validBaseType
def validBaseValue : validBaseType := @CodingTestsSpec.validBase
abbrev validDilatesType := CodingTestsSpec.validDilatesType
def validDilatesValue : validDilatesType := @CodingTestsSpec.validDilates
abbrev intervalPrimesType := CodingTestsSpec.intervalPrimesType
def intervalPrimesValue : intervalPrimesType := @CodingTestsSpec.intervalPrimes
abbrev testPrimesType := CodingTestsSpec.testPrimesType
def testPrimesValue : testPrimesType := @CodingTestsSpec.testPrimes
abbrev testDilatesType := CodingTestsSpec.testDilatesType
def testDilatesValue : testDilatesType := @CodingTestsSpec.testDilates
abbrev uniformAverageType := CodingTestsSpec.uniformAverageType
def uniformAverageValue : uniformAverageType := @CodingTestsSpec.uniformAverage
abbrev starredLengthType := CodingTestsSpec.starredLengthType
def starredLengthValue : starredLengthType := @CodingTestsSpec.starredLength
abbrev starredRowAverageType := CodingTestsSpec.starredRowAverageType
def starredRowAverageValue : starredRowAverageType := @CodingTestsSpec.starredRowAverage
abbrev starredIntervalAverageType := CodingTestsSpec.starredIntervalAverageType
def starredIntervalAverageValue : starredIntervalAverageType := @CodingTestsSpec.starredIntervalAverage

abbrev longCutoffType := CodingBackgroundSpec.longCutoffType
def longCutoffValue : longCutoffType := @CodingBackgroundSpec.longCutoff

abbrev shortCutoffType := CodingLiftSpec.shortCutoffType
def shortCutoffValue : shortCutoffType := @CodingLiftSpec.shortCutoff
abbrev auxiliaryType := CodingLiftSpec.auxiliaryType
def auxiliaryValue : auxiliaryType := @CodingLiftSpec.Auxiliary
abbrev auxiliaryLawType := CodingLiftSpec.auxiliaryLawType
def auxiliaryLawValue : auxiliaryLawType := @CodingLiftSpec.auxiliaryLaw

abbrev longWordType := type_of% @CodingRemoveWeightSpec.LongWord
def longWordValue : longWordType := @CodingRemoveWeightSpec.LongWord
abbrev shortWordType := type_of% @CodingRemoveWeightSpec.ShortWord
def shortWordValue : shortWordType := @CodingRemoveWeightSpec.ShortWord

abbrev testPrimesAtType := CodingMessageSpec.testPrimesAtType
def testPrimesAtValue : testPrimesAtType := @CodingMessageSpec.testPrimesAt
abbrev testPhasesType := CodingMessageSpec.testPhasesType
def testPhasesValue : testPhasesType := @CodingMessageSpec.testPhases
abbrev alphabetType := CodingMessageSpec.alphabetType
def alphabetValue : alphabetType := @CodingMessageSpec.alphabet

abbrev shortLawType := type_of% @CodingCommonSpec.shortLaw
def shortLawValue : shortLawType := @CodingCommonSpec.shortLaw
abbrev backgroundType := type_of% @CodingCommonSpec.background
@[instance_reducible] def backgroundValue : backgroundType := @CodingCommonSpec.background
abbrev shortMessageType := type_of% @CodingCommonSpec.shortMessage
def shortMessageValue : shortMessageType := @CodingCommonSpec.shortMessage
abbrev predictionType := type_of% @CodingCommonSpec.Prediction
def predictionValue : predictionType := @CodingCommonSpec.Prediction
abbrev familyErrorType := type_of% @CodingCommonSpec.familyError
def familyErrorValue : familyErrorType := @CodingCommonSpec.familyError

abbrev longLengthType := ℕ → ℕ → ℕ
def longLengthValue : longLengthType := fun P N => N * P

def rowIndicesAtPhaseStatement : Prop := CodingRowsSpec.rowIndicesAtPhaseStatement
def rowAverageAtPhaseStatement : Prop := CodingRowsSpec.rowAverageAtPhaseStatement.{u}
def divisibilityWeightOneStatement : Prop := CodingRowsSpec.divisibilityWeightOneStatement.{u}
def memIntervalPrimesStatement : Prop := CodingTestsSpec.memIntervalPrimesStatement
def testPrimesNonemptyStatement : Prop := CodingTestsSpec.testPrimesNonemptyStatement
def testPrimesDisjointStatement : Prop := CodingTestsSpec.testPrimesDisjointStatement
def testDilatesValidStatement : Prop := CodingTestsSpec.testDilatesValidStatement
def starredLengthPosStatement : Prop := CodingTestsSpec.starredLengthPosStatement

open CodingModelSpec (PrefixModel scaleCutoff)
open CodingCodeSpec (Block)
open CodingObservableSpec (Observable)
open CodingTableSpec (Table scale)
open CodingRowsSpec (rowAverage rowIndices intervalAverage divisibilityWeight primeWeight)
open CodingTestsSpec (uniformAverage)
open CodingCommonSpec (shortLaw shortMessage Prediction)


/-- Row normalization as a full interval average, also valid for empty rows. -/
def rowAverageEqWeightedStatement : Prop :=
  ∀ (K : Type u) [Field K] (L s : ℕ) [NeZero L] [NeZero s]
    (z : ProfiniteInt) (F : Fin L → K),
    rowAverage K L s z F =
      intervalAverage K L (fun i => divisibilityWeight K s z i.val * F i)

def rowAverageEmptyStatement : Prop :=
  ∀ (K : Type u) [Field K] (L s : ℕ) [NeZero L] [NeZero s]
    (z : ProfiniteInt) (F : Fin L → K),
    rowIndices L s z = ∅ → rowAverage K L s z F = 0

def primeWeightEqUniformAverageStatement : Prop :=
  ∀ (K : Type u) [Field K] (F : Finset Nat.Primes) (hF : F.Nonempty) (z : ProfiniteInt),
    primeWeight K F hF z =
      uniformAverage K F hF (fun p =>
        letI : NeZero p.val := ⟨p.property.ne_zero⟩
        divisibilityWeight K p.val z 0)

/-- The table long cutoff is the same prefix scaling used at a fixed scale. -/
def longCutoffEqScaleCutoffStatement : Prop :=
  ∀ {κ : ℝ} {N : ℕ} (a : Table κ N) (T : CodingModelSpec.Cutoff)
    (hP : 0 < scale a),
    CodingBackgroundSpec.longCutoff a T = scaleCutoff ⟨scale a, hP⟩ T

def shortLawProbabilityStatement : Prop :=
  ∀ {Ω : Type u} [MeasurableSpace Ω] {M : PrefixModel Ω} {κ : ℝ} {N : ℕ+}
    {L : Block M N} {O : Observable M} {B : ℕ} {a : Table κ N.val} {hκ : 0 < κ},
    Prediction L O B a hκ → IsProbabilityMeasure (shortLaw L a)

def shortMessageFiniteRangeStatement : Prop :=
  ∀ {Ω : Type u} [MeasurableSpace Ω] {M : PrefixModel Ω} {κ : ℝ} {N : ℕ+}
    {L : Block M N} {O : Observable M} {B : ℕ} {a : Table κ N.val} {hκ : 0 < κ},
    Prediction L O B a hκ → (Set.range (shortMessage L O a hκ)).Finite

end

end ComplexShiftLimits.Companion.CommonDataSpec
