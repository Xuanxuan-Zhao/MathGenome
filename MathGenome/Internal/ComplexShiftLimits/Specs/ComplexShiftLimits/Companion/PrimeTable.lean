import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Companion.CommonData
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingPropagation

namespace ComplexShiftLimits.Companion.PrimeTableSpec

noncomputable section

universe u

/-! ### The finite table, its product laws and its induced distribution of steps -/

abbrev heightType := type_of% @OrdinaryV89.CodingTableSpec.height
def heightValue : heightType := @OrdinaryV89.CodingTableSpec.height

abbrev gammaType := type_of% @OrdinaryV89.CodingTableSpec.gamma
def gammaValue : gammaType := @OrdinaryV89.CodingTableSpec.gamma

abbrev exponentLowerType := type_of% @OrdinaryV89.CodingTableSpec.exponentLower
def exponentLowerValue : exponentLowerType := @OrdinaryV89.CodingTableSpec.exponentLower

abbrev exponentUpperType := type_of% @OrdinaryV89.CodingTableSpec.exponentUpper
def exponentUpperValue : exponentUpperType := @OrdinaryV89.CodingTableSpec.exponentUpper

abbrev exponentRangeType := type_of% @OrdinaryV89.CodingTableSpec.exponentRange
def exponentRangeValue : exponentRangeType := @OrdinaryV89.CodingTableSpec.exponentRange

abbrev ExponentsType := type_of% @OrdinaryV89.CodingTableSpec.Exponents
def ExponentsValue : ExponentsType := @OrdinaryV89.CodingTableSpec.Exponents

abbrev primeBinType := type_of% @OrdinaryV89.CodingTableSpec.primeBin
def primeBinValue : primeBinType := @OrdinaryV89.CodingTableSpec.primeBin

abbrev subsetSizeType := type_of% @OrdinaryV89.CodingTableSpec.subsetSize
def subsetSizeValue : subsetSizeType := @OrdinaryV89.CodingTableSpec.subsetSize

abbrev subsetChoicesType := type_of% @OrdinaryV89.CodingTableSpec.subsetChoices
def subsetChoicesValue : subsetChoicesType := @OrdinaryV89.CodingTableSpec.subsetChoices

abbrev SubsetsType := type_of% @OrdinaryV89.CodingTableSpec.Subsets
def SubsetsValue : SubsetsType := @OrdinaryV89.CodingTableSpec.Subsets

abbrev TableType := type_of% @OrdinaryV89.CodingTableSpec.Table
def TableValue : TableType := @OrdinaryV89.CodingTableSpec.Table

abbrev AType := type_of% @OrdinaryV89.CodingTableSpec.A
def AValue : AType := @OrdinaryV89.CodingTableSpec.A

abbrev prefixScaleType := type_of% @OrdinaryV89.CodingTableSpec.prefixScale
def prefixScaleValue : prefixScaleType := @OrdinaryV89.CodingTableSpec.prefixScale

abbrev scaleType := type_of% @OrdinaryV89.CodingTableSpec.scale
def scaleValue : scaleType := @OrdinaryV89.CodingTableSpec.scale

abbrev DType := type_of% @OrdinaryV89.CodingTableSpec.D
def DValue : DType := @OrdinaryV89.CodingTableSpec.D

abbrev exponentMassType := type_of% @OrdinaryV89.CodingTableSpec.exponentMass
def exponentMassValue : exponentMassType := @OrdinaryV89.CodingTableSpec.exponentMass

abbrev subsetMassType := type_of% @OrdinaryV89.CodingTableSpec.subsetMass
def subsetMassValue : subsetMassType := @OrdinaryV89.CodingTableSpec.subsetMass

abbrev tableMassType := type_of% @OrdinaryV89.CodingTableSpec.tableMass
def tableMassValue : tableMassType := @OrdinaryV89.CodingTableSpec.tableMass

abbrev tableAverageType := type_of% @OrdinaryV89.CodingTableSpec.tableAverage
def tableAverageValue : tableAverageType := @OrdinaryV89.CodingTableSpec.tableAverage

abbrev LaterType := type_of% @OrdinaryV89.CodingTableSpec.Later
def LaterValue : LaterType := @OrdinaryV89.CodingTableSpec.Later

abbrev LevelDrawType := type_of% @OrdinaryV89.CodingTableSpec.LevelDraw
def LevelDrawValue : LevelDrawType := @OrdinaryV89.CodingTableSpec.LevelDraw

abbrev levelStepType := type_of% @OrdinaryV89.CodingTableSpec.levelStep
def levelStepValue : levelStepType := @OrdinaryV89.CodingTableSpec.levelStep

abbrev levelMassType := type_of% @OrdinaryV89.CodingTableSpec.levelMass
def levelMassValue : levelMassType := @OrdinaryV89.CodingTableSpec.levelMass

abbrev stepAverageType := type_of% @OrdinaryV89.CodingTableSpec.stepAverage
def stepAverageValue : stepAverageType := @OrdinaryV89.CodingTableSpec.stepAverage

abbrev tableMeasurableSpaceType := type_of% @OrdinaryV89.CodingTableSpec.tableMeasurableSpace
@[instance_reducible] def tableMeasurableSpaceValue : tableMeasurableSpaceType := @OrdinaryV89.CodingTableSpec.tableMeasurableSpace

abbrev jointLawType := type_of% @OrdinaryV89.CodingTableSpec.jointLaw
def jointLawValue : jointLawType := @OrdinaryV89.CodingTableSpec.jointLaw

/-! ### The long sample drawn after the table -/

abbrev longLawType := type_of% @OrdinaryV89.CodingSameSpec.longLaw
def longLawValue : longLawType := @OrdinaryV89.CodingSameSpec.longLaw

/-! ### The fixed-table background and the message of actual letters -/

abbrev internalPrimesType := type_of% @OrdinaryV89.CodingBackgroundSpec.internalPrimes
def internalPrimesValue : internalPrimesType := @OrdinaryV89.CodingBackgroundSpec.internalPrimes

abbrev samplePhaseType := type_of% @OrdinaryV89.CodingBackgroundSpec.samplePhase
def samplePhaseValue : samplePhaseType := @OrdinaryV89.CodingBackgroundSpec.samplePhase

abbrev initialInformationType := type_of% @OrdinaryV89.CodingBackgroundSpec.initialInformation
@[instance_reducible] def initialInformationValue : initialInformationType := @OrdinaryV89.CodingBackgroundSpec.initialInformation

abbrev firstLevelType := type_of% @OrdinaryV89.CodingBackgroundSpec.firstLevel
def firstLevelValue : firstLevelType := @OrdinaryV89.CodingBackgroundSpec.firstLevel

abbrev firstStepsType := type_of% @OrdinaryV89.CodingBackgroundSpec.firstSteps
def firstStepsValue : firstStepsType := @OrdinaryV89.CodingBackgroundSpec.firstSteps

abbrev slotPositionType := type_of% @OrdinaryV89.CodingBackgroundSpec.slotPosition
def slotPositionValue : slotPositionType := @OrdinaryV89.CodingBackgroundSpec.slotPosition

abbrev messageType := type_of% @OrdinaryV89.CodingBackgroundSpec.message
def messageValue : messageType := @OrdinaryV89.CodingBackgroundSpec.message

abbrev informationType := type_of% @OrdinaryV89.CodingBackgroundSpec.information
@[instance_reducible] def informationValue : informationType := @OrdinaryV89.CodingBackgroundSpec.information

/-! ### The two long samples over the information including the message -/

abbrev longMeasureType := type_of% @OrdinaryV89.CodingPropagationSpec.longMeasure
def longMeasureValue : longMeasureType := @OrdinaryV89.CodingPropagationSpec.longMeasure

abbrev ConditionalPairType := type_of% @OrdinaryV89.CodingPropagationSpec.ConditionalPair
def ConditionalPairValue : ConditionalPairType := @OrdinaryV89.CodingPropagationSpec.ConditionalPair

abbrev TableCouplingType := type_of% @OrdinaryV89.CodingPropagationSpec.TableCoupling
def TableCouplingValue : TableCouplingType := @OrdinaryV89.CodingPropagationSpec.TableCoupling

abbrev stepPNatType := type_of% @OrdinaryV89.CodingPropagationSpec.stepPNat
def stepPNatValue : stepPNatType := @OrdinaryV89.CodingPropagationSpec.stepPNat

abbrev lastLevelType := type_of% @OrdinaryV89.CodingPropagationSpec.lastLevel
def lastLevelValue : lastLevelType := @OrdinaryV89.CodingPropagationSpec.lastLevel

def memExponentRangeStatement : Prop := OrdinaryV89.CodingTableSpec.memExponentRangeStatement

def subsetSpecificationStatement : Prop := OrdinaryV89.CodingTableSpec.subsetSpecificationStatement

def scaleAtLastStatement : Prop := OrdinaryV89.CodingTableSpec.scaleAtLastStatement

/-- The occupied slots enumerate precisely the positions of the row at the given phase. -/
def slotsCoverRowStatement : Prop := OrdinaryV89.CodingBackgroundSpec.slotsCoverRowStatement

/-- The conditional product law exists for every fixed table and positive prefix cutoff. -/
def couplingExistsStatement : Prop := OrdinaryV89.CodingPropagationSpec.couplingStatement.{u}

/-- On a table atom the long sample has the prefix law at that table's scale. -/
def longLawSliceStatement : Prop :=
  ∀ {Ω : Type u} [MeasurableSpace Ω] {κ : ℝ} {N : ℕ}
    (P : OrdinaryV89.CodingModelSpec.PrefixData Ω)
    (T : OrdinaryV89.CodingModelSpec.Cutoff)
    (a : OrdinaryV89.CodingTableSpec.Table κ N) (s : Set Ω), MeasurableSet s →
      OrdinaryV89.CodingSameSpec.longLaw P T ({a} ×ˢ s) =
        ENNReal.ofReal (OrdinaryV89.CodingTableSpec.tableMass a) *
          P.M (OrdinaryV89.CodingBackgroundSpec.longCutoff a T) s

end

end ComplexShiftLimits.Companion.PrimeTableSpec
