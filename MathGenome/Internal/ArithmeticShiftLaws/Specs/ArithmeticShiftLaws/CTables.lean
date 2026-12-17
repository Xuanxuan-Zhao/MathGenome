import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.BCodingData
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Companion.PrimeTableBounds
import Mathlib.Data.Finset.Sum

open Filter MeasureTheory OrdinaryV89 ComplexShiftLimits.Companion

namespace ArithmeticShiftLaws.CTablesSpecs

noncomputable section

universe u

/-! The finite exponents and prime draws, the long sample at each table's scale,
and the information available before and after the first-level message. -/

abbrev heightType := PrimeTableSpec.heightType
def heightValue : heightType := @PrimeTableSpec.heightValue

abbrev gammaType := PrimeTableSpec.gammaType
def gammaValue : gammaType := @PrimeTableSpec.gammaValue

abbrev exponentLowerType := PrimeTableSpec.exponentLowerType
def exponentLowerValue : exponentLowerType := @PrimeTableSpec.exponentLowerValue

abbrev exponentUpperType := PrimeTableSpec.exponentUpperType
def exponentUpperValue : exponentUpperType := @PrimeTableSpec.exponentUpperValue

abbrev exponentRangeType := PrimeTableSpec.exponentRangeType
def exponentRangeValue : exponentRangeType := @PrimeTableSpec.exponentRangeValue

abbrev ExponentsType := PrimeTableSpec.ExponentsType
def ExponentsValue : ExponentsType := @PrimeTableSpec.ExponentsValue

abbrev primeBinType := PrimeTableSpec.primeBinType
def primeBinValue : primeBinType := @PrimeTableSpec.primeBinValue

abbrev subsetSizeType := PrimeTableSpec.subsetSizeType
def subsetSizeValue : subsetSizeType := @PrimeTableSpec.subsetSizeValue

abbrev subsetChoicesType := PrimeTableSpec.subsetChoicesType
def subsetChoicesValue : subsetChoicesType := @PrimeTableSpec.subsetChoicesValue

abbrev SubsetsType := PrimeTableSpec.SubsetsType
def SubsetsValue : SubsetsType := @PrimeTableSpec.SubsetsValue

abbrev TableType := PrimeTableSpec.TableType
def TableValue : TableType := @PrimeTableSpec.TableValue

abbrev AType := PrimeTableSpec.AType
def AValue : AType := @PrimeTableSpec.AValue

abbrev prefixScaleType := PrimeTableSpec.prefixScaleType
def prefixScaleValue : prefixScaleType := @PrimeTableSpec.prefixScaleValue

abbrev scaleType := PrimeTableSpec.scaleType
def scaleValue : scaleType := @PrimeTableSpec.scaleValue

abbrev DType := PrimeTableSpec.DType
def DValue : DType := @PrimeTableSpec.DValue

abbrev exponentMassType := PrimeTableSpec.exponentMassType
def exponentMassValue : exponentMassType := @PrimeTableSpec.exponentMassValue

abbrev subsetMassType := PrimeTableSpec.subsetMassType
def subsetMassValue : subsetMassType := @PrimeTableSpec.subsetMassValue

abbrev tableMassType := PrimeTableSpec.tableMassType
def tableMassValue : tableMassType := @PrimeTableSpec.tableMassValue

abbrev tableAverageType := PrimeTableSpec.tableAverageType
def tableAverageValue : tableAverageType := @PrimeTableSpec.tableAverageValue

abbrev LaterType := PrimeTableSpec.LaterType
def LaterValue : LaterType := @PrimeTableSpec.LaterValue

abbrev LevelDrawType := PrimeTableSpec.LevelDrawType
def LevelDrawValue : LevelDrawType := @PrimeTableSpec.LevelDrawValue

abbrev levelStepType := PrimeTableSpec.levelStepType
def levelStepValue : levelStepType := @PrimeTableSpec.levelStepValue

abbrev levelMassType := PrimeTableSpec.levelMassType
def levelMassValue : levelMassType := @PrimeTableSpec.levelMassValue

abbrev stepAverageType := PrimeTableSpec.stepAverageType
def stepAverageValue : stepAverageType := @PrimeTableSpec.stepAverageValue

abbrev tableMeasurableSpaceType := PrimeTableSpec.tableMeasurableSpaceType
@[instance_reducible] def tableMeasurableSpaceValue : tableMeasurableSpaceType := @PrimeTableSpec.tableMeasurableSpaceValue

abbrev jointLawType := PrimeTableSpec.jointLawType
def jointLawValue : jointLawType := @PrimeTableSpec.jointLawValue

abbrev longLawType := PrimeTableSpec.longLawType
def longLawValue : longLawType := @PrimeTableSpec.longLawValue

abbrev internalPrimesType := PrimeTableSpec.internalPrimesType
def internalPrimesValue : internalPrimesType := @PrimeTableSpec.internalPrimesValue

abbrev samplePhaseType := PrimeTableSpec.samplePhaseType
def samplePhaseValue : samplePhaseType := @PrimeTableSpec.samplePhaseValue

abbrev initialInformationType := PrimeTableSpec.initialInformationType
@[instance_reducible] def initialInformationValue : initialInformationType := @PrimeTableSpec.initialInformationValue

abbrev firstLevelType := PrimeTableSpec.firstLevelType
def firstLevelValue : firstLevelType := @PrimeTableSpec.firstLevelValue

abbrev firstStepsType := PrimeTableSpec.firstStepsType
def firstStepsValue : firstStepsType := @PrimeTableSpec.firstStepsValue

abbrev slotPositionType := PrimeTableSpec.slotPositionType
def slotPositionValue : slotPositionType := @PrimeTableSpec.slotPositionValue

abbrev messageType := PrimeTableSpec.messageType
def messageValue : messageType := @PrimeTableSpec.messageValue

abbrev informationType := PrimeTableSpec.informationType
@[instance_reducible] def informationValue : informationType := @PrimeTableSpec.informationValue

abbrev longMeasureType := PrimeTableSpec.longMeasureType
def longMeasureValue : longMeasureType := @PrimeTableSpec.longMeasureValue

abbrev ConditionalPairType := PrimeTableSpec.ConditionalPairType
def ConditionalPairValue : ConditionalPairType := @PrimeTableSpec.ConditionalPairValue

abbrev TableCouplingType := PrimeTableSpec.TableCouplingType
def TableCouplingValue : TableCouplingType := @PrimeTableSpec.TableCouplingValue

abbrev stepPNatType := PrimeTableSpec.stepPNatType
def stepPNatValue : stepPNatType := @PrimeTableSpec.stepPNatValue

abbrev lastLevelType := PrimeTableSpec.lastLevelType
def lastLevelValue : lastLevelType := @PrimeTableSpec.lastLevelValue

abbrev testFamilyType := CommonDataSpec.testFamilyType
def testFamilyValue : testFamilyType := @CommonDataSpec.testFamilyValue

abbrev dyadicType := CommonDataSpec.dyadicType
def dyadicValue : dyadicType := @CommonDataSpec.dyadicValue

abbrev validBaseType := CommonDataSpec.validBaseType
def validBaseValue : validBaseType := @CommonDataSpec.validBaseValue

abbrev validDilatesType := CommonDataSpec.validDilatesType
def validDilatesValue : validDilatesType := @CommonDataSpec.validDilatesValue

abbrev intervalPrimesType := CommonDataSpec.intervalPrimesType
def intervalPrimesValue : intervalPrimesType := @CommonDataSpec.intervalPrimesValue

abbrev testPrimesType := CommonDataSpec.testPrimesType
def testPrimesValue : testPrimesType := @CommonDataSpec.testPrimesValue

abbrev testDilatesType := CommonDataSpec.testDilatesType
def testDilatesValue : testDilatesType := @CommonDataSpec.testDilatesValue

abbrev longCutoffType := CommonDataSpec.longCutoffType
def longCutoffValue : longCutoffType := @CommonDataSpec.longCutoffValue

abbrev testPrimesAtType := CommonDataSpec.testPrimesAtType
def testPrimesAtValue : testPrimesAtType := @CommonDataSpec.testPrimesAtValue

abbrev testPhasesType := CommonDataSpec.testPhasesType
def testPhasesValue : testPhasesType := @CommonDataSpec.testPhasesValue

abbrev alphabetType := CommonDataSpec.alphabetType
def alphabetValue : alphabetType := @CommonDataSpec.alphabetValue

abbrev longLengthType := CommonDataSpec.longLengthType
def longLengthValue : longLengthType := @CommonDataSpec.longLengthValue

def memExponentRangeStatement : Prop := PrimeTableSpec.memExponentRangeStatement

def subsetSpecificationStatement : Prop := PrimeTableSpec.subsetSpecificationStatement

def scaleAtLastStatement : Prop := PrimeTableSpec.scaleAtLastStatement

def tableLawsStatement : Prop := PrimeTableBoundsSpec.tableLawsStatement

def stepLawsStatement : Prop := PrimeTableBoundsSpec.stepLawsStatement

def longLawSliceStatement : Prop := PrimeTableSpec.longLawSliceStatement.{u}

def longSampleLawStatement : Prop := PrimeTableBoundsSpec.longSampleLawStatement.{u}

def conditionalMeanStatement : Prop := PrimeTableBoundsSpec.conditionalMeanStatement.{u}

def longCutoffEqScaleCutoffStatement : Prop := CommonDataSpec.longCutoffEqScaleCutoffStatement

def slotsCoverRowStatement : Prop := PrimeTableSpec.slotsCoverRowStatement

def rowsReportedStatement : Prop := CodingMessageSpec.rowsReportedStatement.{u}

def positionsKnownStatement : Prop := CodingMessageSpec.positionsKnownStatement.{u}

def conditionalPhasesStatement : Prop := CodingMessageSpec.conditionalPhasesStatement.{u}

def messageMemAlphabetStatement : Prop := CodingMessageSpec.messageMemAlphabetStatement.{u}

def initialInformationLeCompletedStatement : Prop := CodingBackgroundSpec.initialInformationLeCompletedStatement.{u}

def informationLeCompletedStatement : Prop := CodingBackgroundSpec.informationLeCompletedStatement.{u}

def couplingExistsStatement : Prop := PrimeTableSpec.couplingExistsStatement.{u}

open CodingModelSpec (PrefixData PrefixModel)
open CodingObservableSpec (Observable word)
open CodingTableSpec (Table scale)
open CodingBackgroundSpec (firstSteps initialInformation information samplePhase slotPosition)

/-- The literal blank symbol is separate from every real letter, including zero. -/
def paddedMessageValue {Ω : Type u} [MeasurableSpace Ω] {M : PrefixModel Ω}
    (V : Observable M) {κ : ℝ} {N : ℕ} (a : Table κ N) (hκ : 0 < κ) (y : Ω) :
    ↥(firstSteps a hκ) → Fin N → Unit ⊕ ℝ :=
  fun s l =>
    match slotPosition a (samplePhase M.toPrefixData s.val y) l with
    | none => Sum.inl ()
    | some i => Sum.inr (word V (N * scale a) y i)

abbrev paddedMessageType := type_of% @paddedMessageValue

/-- A single message list for the fixed table, independent of the sample and its phases. -/
def paddedAlphabetValue {Ω : Type u} [MeasurableSpace Ω] {M : PrefixModel Ω}
    (V : Observable M) {κ : ℝ} {N : ℕ} (a : Table κ N) (hκ : 0 < κ) :
    Finset (↥(firstSteps a hκ) → Fin N → Unit ⊕ ℝ) := by
  classical
  exact Fintype.piFinset fun _ => Fintype.piFinset fun _ =>
    ({()} : Finset Unit).disjSum V.finite_range.toFinset

abbrev paddedAlphabetType := type_of% @paddedAlphabetValue

/-- Join the background with the sigma field of the actual padded message. -/
@[instance_reducible] def paddedInformationValue {Ω : Type u} [MeasurableSpace Ω]
    {M : PrefixModel Ω} (V : Observable M) {κ : ℝ} {N : ℕ} (a : Table κ N) (hκ : 0 < κ) :
    MeasurableSpace Ω :=
  initialInformation M.toPrefixData a ⊔ MeasurableSpace.comap (paddedMessageValue V a hκ) inferInstance

abbrev paddedInformationType := type_of% @paddedInformationValue

def priorLeInitialInformationStatement : Prop :=
  ∀ {Ω : Type u} [MeasurableSpace Ω] (P : PrefixData Ω) {κ : ℝ} {N : ℕ} (a : Table κ N),
    P.lowPrimeInformation N ≤ initialInformation P a

def paddedMessageMemAlphabetStatement : Prop :=
  ∀ {Ω : Type u} [MeasurableSpace Ω] {M : PrefixModel Ω} (V : Observable M)
    {κ : ℝ} {N : ℕ} (a : Table κ N) (hκ : 0 < κ) (y : Ω),
    paddedMessageValue V a hκ y ∈ paddedAlphabetValue V a hκ

def paddedAlphabetCardStatement : Prop :=
  ∀ {Ω : Type u} [MeasurableSpace Ω] {M : PrefixModel Ω} (V : Observable M)
    {κ : ℝ} {N : ℕ} (a : Table κ N) (hκ : 0 < κ),
    (paddedAlphabetValue V a hκ).card =
      (1 + V.finite_range.toFinset.card) ^ (N * (firstSteps a hκ).card)

/-- Known addresses allow the canonical numeric padding and the literal blank
symbol to generate exactly the same information after joining the background. -/
def paddedInformationEqStatement : Prop :=
  ∀ (κ : ℝ) (hκ : 0 < κ), κ < 1 → ∀ B : ℕ, CodingTestsSpec.validBase B →
    ∀ᶠ N : ℕ in atTop, ∀ (a : Table κ N) {Ω : Type u} [MeasurableSpace Ω]
      {M : PrefixModel Ω} (V : Observable M),
      paddedInformationValue V a hκ = information V a hκ

end

end ArithmeticShiftLaws.CTablesSpecs
