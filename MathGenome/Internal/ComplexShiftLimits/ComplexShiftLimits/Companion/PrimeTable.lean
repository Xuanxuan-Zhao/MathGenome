import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Companion.PrimeTable
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingPropagation

namespace ComplexShiftLimits.Companion.PrimeTable

open OrdinaryV89

noncomputable section

universe u

/-! ### The finite table, its product laws and its induced distribution of steps -/

abbrev height : PrimeTableSpec.heightType := @CodingTableSpec.height

abbrev gamma : PrimeTableSpec.gammaType := @CodingTableSpec.gamma

abbrev exponentLower : PrimeTableSpec.exponentLowerType := @CodingTableSpec.exponentLower

abbrev exponentUpper : PrimeTableSpec.exponentUpperType := @CodingTableSpec.exponentUpper

abbrev exponentRange : PrimeTableSpec.exponentRangeType := @CodingTableSpec.exponentRange

abbrev Exponents : PrimeTableSpec.ExponentsType := @CodingTableSpec.Exponents

abbrev primeBin : PrimeTableSpec.primeBinType := @CodingTableSpec.primeBin

abbrev subsetSize : PrimeTableSpec.subsetSizeType := @CodingTableSpec.subsetSize

abbrev subsetChoices : PrimeTableSpec.subsetChoicesType := @CodingTableSpec.subsetChoices

abbrev Subsets : PrimeTableSpec.SubsetsType := @CodingTableSpec.Subsets

abbrev Table : PrimeTableSpec.TableType := @CodingTableSpec.Table

abbrev A : PrimeTableSpec.AType := @CodingTableSpec.A

abbrev prefixScale : PrimeTableSpec.prefixScaleType := @CodingTableSpec.prefixScale

abbrev scale : PrimeTableSpec.scaleType := @CodingTableSpec.scale

abbrev D : PrimeTableSpec.DType := @CodingTableSpec.D

abbrev exponentMass : PrimeTableSpec.exponentMassType := @CodingTableSpec.exponentMass

abbrev subsetMass : PrimeTableSpec.subsetMassType := @CodingTableSpec.subsetMass

abbrev tableMass : PrimeTableSpec.tableMassType := @CodingTableSpec.tableMass

abbrev tableAverage : PrimeTableSpec.tableAverageType := @CodingTableSpec.tableAverage

abbrev Later : PrimeTableSpec.LaterType := @CodingTableSpec.Later

abbrev LevelDraw : PrimeTableSpec.LevelDrawType := @CodingTableSpec.LevelDraw

abbrev levelStep : PrimeTableSpec.levelStepType := @CodingTableSpec.levelStep

abbrev levelMass : PrimeTableSpec.levelMassType := @CodingTableSpec.levelMass

abbrev stepAverage : PrimeTableSpec.stepAverageType := @CodingTableSpec.stepAverage

abbrev tableMeasurableSpace : PrimeTableSpec.tableMeasurableSpaceType := @CodingTableSpec.tableMeasurableSpace

abbrev jointLaw : PrimeTableSpec.jointLawType := @CodingTableSpec.jointLaw

/-! ### The long sample drawn after the table -/

abbrev longLaw : PrimeTableSpec.longLawType := @CodingSameSpec.longLaw

/-! ### The fixed-table background and the message of actual letters -/

abbrev internalPrimes : PrimeTableSpec.internalPrimesType := @CodingBackgroundSpec.internalPrimes

abbrev samplePhase : PrimeTableSpec.samplePhaseType := @CodingBackgroundSpec.samplePhase

abbrev initialInformation : PrimeTableSpec.initialInformationType := @CodingBackgroundSpec.initialInformation

abbrev firstLevel : PrimeTableSpec.firstLevelType := @CodingBackgroundSpec.firstLevel

abbrev firstSteps : PrimeTableSpec.firstStepsType := @CodingBackgroundSpec.firstSteps

abbrev slotPosition : PrimeTableSpec.slotPositionType := @CodingBackgroundSpec.slotPosition

abbrev message : PrimeTableSpec.messageType := @CodingBackgroundSpec.message

abbrev information : PrimeTableSpec.informationType := @CodingBackgroundSpec.information

/-! ### The two long samples over the information including the message -/

abbrev longMeasure : PrimeTableSpec.longMeasureType := @CodingPropagationSpec.longMeasure

abbrev ConditionalPair : PrimeTableSpec.ConditionalPairType := @CodingPropagationSpec.ConditionalPair

abbrev TableCoupling : PrimeTableSpec.TableCouplingType := @CodingPropagationSpec.TableCoupling

abbrev stepPNat : PrimeTableSpec.stepPNatType := @CodingPropagationSpec.stepPNat

abbrev lastLevel : PrimeTableSpec.lastLevelType := @CodingPropagationSpec.lastLevel

theorem memExponentRange : PrimeTableSpec.memExponentRangeStatement :=
  CodingTable.memExponentRange

theorem subsetSpecification : PrimeTableSpec.subsetSpecificationStatement :=
  CodingTable.subsetSpecification

theorem scaleAtLast : PrimeTableSpec.scaleAtLastStatement :=
  CodingTable.scaleAtLast

theorem slotsCoverRow : PrimeTableSpec.slotsCoverRowStatement :=
  CodingBackground.slotsCoverRow

theorem couplingExists : PrimeTableSpec.couplingExistsStatement.{u} :=
  CodingPropagation.coupling

theorem longLawSlice : PrimeTableSpec.longLawSliceStatement.{u} := by
  intro Ω _ κ N P T a s hs
  have h := CodingTable.jointLawSlice κ N
    (fun t => if ht : 0 < t then P.M ⟨t, ht⟩ else 0) T.val a s hs
  have hpos : 0 < (CodingTableSpec.scale a : ℝ) * T.val :=
    (CodingBackgroundSpec.longCutoff a T).property
  rw [dite_eq_left hpos] at h
  exact h

end

end ComplexShiftLimits.Companion.PrimeTable
