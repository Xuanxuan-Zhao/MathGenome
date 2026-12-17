import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.CTables
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Companion.PrimeTableBounds
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Companion.PrimeTable
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Companion.CommonData

open Filter MeasureTheory OrdinaryV89 ComplexShiftLimits.Companion

namespace ArithmeticShiftLaws.CTables

noncomputable section

universe u

abbrev height : CTablesSpecs.heightType := @CTablesSpecs.heightValue
abbrev gamma : CTablesSpecs.gammaType := @CTablesSpecs.gammaValue
abbrev exponentLower : CTablesSpecs.exponentLowerType := @CTablesSpecs.exponentLowerValue
abbrev exponentUpper : CTablesSpecs.exponentUpperType := @CTablesSpecs.exponentUpperValue
abbrev exponentRange : CTablesSpecs.exponentRangeType := @CTablesSpecs.exponentRangeValue
abbrev Exponents : CTablesSpecs.ExponentsType := @CTablesSpecs.ExponentsValue
abbrev primeBin : CTablesSpecs.primeBinType := @CTablesSpecs.primeBinValue
abbrev subsetSize : CTablesSpecs.subsetSizeType := @CTablesSpecs.subsetSizeValue
abbrev subsetChoices : CTablesSpecs.subsetChoicesType := @CTablesSpecs.subsetChoicesValue
abbrev Subsets : CTablesSpecs.SubsetsType := @CTablesSpecs.SubsetsValue
abbrev Table : CTablesSpecs.TableType := @CTablesSpecs.TableValue
abbrev A : CTablesSpecs.AType := @CTablesSpecs.AValue
abbrev prefixScale : CTablesSpecs.prefixScaleType := @CTablesSpecs.prefixScaleValue
abbrev scale : CTablesSpecs.scaleType := @CTablesSpecs.scaleValue
abbrev D : CTablesSpecs.DType := @CTablesSpecs.DValue
abbrev exponentMass : CTablesSpecs.exponentMassType := @CTablesSpecs.exponentMassValue
abbrev subsetMass : CTablesSpecs.subsetMassType := @CTablesSpecs.subsetMassValue
abbrev tableMass : CTablesSpecs.tableMassType := @CTablesSpecs.tableMassValue
abbrev tableAverage : CTablesSpecs.tableAverageType := @CTablesSpecs.tableAverageValue
abbrev Later : CTablesSpecs.LaterType := @CTablesSpecs.LaterValue
abbrev LevelDraw : CTablesSpecs.LevelDrawType := @CTablesSpecs.LevelDrawValue
abbrev levelStep : CTablesSpecs.levelStepType := @CTablesSpecs.levelStepValue
abbrev levelMass : CTablesSpecs.levelMassType := @CTablesSpecs.levelMassValue
abbrev stepAverage : CTablesSpecs.stepAverageType := @CTablesSpecs.stepAverageValue
abbrev tableMeasurableSpace : CTablesSpecs.tableMeasurableSpaceType := @CTablesSpecs.tableMeasurableSpaceValue
abbrev jointLaw : CTablesSpecs.jointLawType := @CTablesSpecs.jointLawValue
abbrev longLaw : CTablesSpecs.longLawType := @CTablesSpecs.longLawValue
abbrev internalPrimes : CTablesSpecs.internalPrimesType := @CTablesSpecs.internalPrimesValue
abbrev samplePhase : CTablesSpecs.samplePhaseType := @CTablesSpecs.samplePhaseValue
abbrev initialInformation : CTablesSpecs.initialInformationType := @CTablesSpecs.initialInformationValue
abbrev firstLevel : CTablesSpecs.firstLevelType := @CTablesSpecs.firstLevelValue
abbrev firstSteps : CTablesSpecs.firstStepsType := @CTablesSpecs.firstStepsValue
abbrev slotPosition : CTablesSpecs.slotPositionType := @CTablesSpecs.slotPositionValue
abbrev message : CTablesSpecs.messageType := @CTablesSpecs.messageValue
abbrev information : CTablesSpecs.informationType := @CTablesSpecs.informationValue
abbrev longMeasure : CTablesSpecs.longMeasureType := @CTablesSpecs.longMeasureValue
abbrev ConditionalPair : CTablesSpecs.ConditionalPairType := @CTablesSpecs.ConditionalPairValue
abbrev TableCoupling : CTablesSpecs.TableCouplingType := @CTablesSpecs.TableCouplingValue
abbrev stepPNat : CTablesSpecs.stepPNatType := @CTablesSpecs.stepPNatValue
abbrev lastLevel : CTablesSpecs.lastLevelType := @CTablesSpecs.lastLevelValue
abbrev testFamily : CTablesSpecs.testFamilyType := @CTablesSpecs.testFamilyValue
abbrev dyadic : CTablesSpecs.dyadicType := @CTablesSpecs.dyadicValue
abbrev validBase : CTablesSpecs.validBaseType := @CTablesSpecs.validBaseValue
abbrev validDilates : CTablesSpecs.validDilatesType := @CTablesSpecs.validDilatesValue
abbrev intervalPrimes : CTablesSpecs.intervalPrimesType := @CTablesSpecs.intervalPrimesValue
abbrev testPrimes : CTablesSpecs.testPrimesType := @CTablesSpecs.testPrimesValue
abbrev testDilates : CTablesSpecs.testDilatesType := @CTablesSpecs.testDilatesValue
abbrev longCutoff : CTablesSpecs.longCutoffType := @CTablesSpecs.longCutoffValue
abbrev testPrimesAt : CTablesSpecs.testPrimesAtType := @CTablesSpecs.testPrimesAtValue
abbrev testPhases : CTablesSpecs.testPhasesType := @CTablesSpecs.testPhasesValue
abbrev alphabet : CTablesSpecs.alphabetType := @CTablesSpecs.alphabetValue
abbrev longLength : CTablesSpecs.longLengthType := @CTablesSpecs.longLengthValue

theorem memExponentRange : CTablesSpecs.memExponentRangeStatement :=
  PrimeTable.memExponentRange

theorem subsetSpecification : CTablesSpecs.subsetSpecificationStatement :=
  PrimeTable.subsetSpecification

theorem scaleAtLast : CTablesSpecs.scaleAtLastStatement :=
  PrimeTable.scaleAtLast

theorem tableLaws : CTablesSpecs.tableLawsStatement :=
  PrimeTableBounds.tableLaws

theorem stepLaws : CTablesSpecs.stepLawsStatement :=
  PrimeTableBounds.stepLaws

theorem longLawSlice : CTablesSpecs.longLawSliceStatement.{u} :=
  PrimeTable.longLawSlice

theorem longSampleLaw : CTablesSpecs.longSampleLawStatement.{u} :=
  PrimeTableBounds.longSampleLaw

theorem conditionalMean : CTablesSpecs.conditionalMeanStatement.{u} :=
  PrimeTableBounds.conditionalMean

theorem longCutoffEqScaleCutoff : CTablesSpecs.longCutoffEqScaleCutoffStatement :=
  CommonData.longCutoffEqScaleCutoff

theorem slotsCoverRow : CTablesSpecs.slotsCoverRowStatement :=
  PrimeTable.slotsCoverRow

theorem rowsReported : CTablesSpecs.rowsReportedStatement.{u} :=
  CodingMessage.rowsReported

theorem positionsKnown : CTablesSpecs.positionsKnownStatement.{u} :=
  CodingMessage.positionsKnown

theorem conditionalPhases : CTablesSpecs.conditionalPhasesStatement.{u} :=
  CodingMessage.conditionalPhases

theorem messageMemAlphabet : CTablesSpecs.messageMemAlphabetStatement.{u} :=
  CodingMessage.messageMemAlphabet

theorem initialInformationLeCompleted : CTablesSpecs.initialInformationLeCompletedStatement.{u} :=
  CodingBackground.initialInformationLeCompleted

theorem informationLeCompleted : CTablesSpecs.informationLeCompletedStatement.{u} :=
  CodingBackground.informationLeCompleted

theorem couplingExists : CTablesSpecs.couplingExistsStatement.{u} :=
  PrimeTable.couplingExists

abbrev paddedMessage : CTablesSpecs.paddedMessageType := @CTablesSpecs.paddedMessageValue
abbrev paddedAlphabet : CTablesSpecs.paddedAlphabetType := @CTablesSpecs.paddedAlphabetValue
abbrev paddedInformation : CTablesSpecs.paddedInformationType := @CTablesSpecs.paddedInformationValue

theorem priorLeInitialInformation : CTablesSpecs.priorLeInitialInformationStatement.{u} := by
  intro Ω mΩ P κ N a
  exact le_sup_left

theorem paddedMessageMemAlphabet : CTablesSpecs.paddedMessageMemAlphabetStatement.{u} := by
  classical
  intro Ω mΩ M V κ N a hκ y
  unfold CTablesSpecs.paddedAlphabetValue
  refine Fintype.mem_piFinset.mpr fun s => Fintype.mem_piFinset.mpr fun l => ?_
  unfold CTablesSpecs.paddedMessageValue
  cases CodingBackgroundSpec.slotPosition a
      (CodingBackgroundSpec.samplePhase M.toPrefixData s.val y) l with
  | none => simp
  | some i =>
    rw [Finset.inr_mem_disjSum, Set.Finite.mem_toFinset]
    exact ⟨CodingObservableSpec.shift M (i.val : ℤ) y, rfl⟩

theorem paddedAlphabetCard : CTablesSpecs.paddedAlphabetCardStatement.{u} := by
  classical
  intro Ω mΩ M V κ N a hκ
  simp [CTablesSpecs.paddedAlphabetValue, pow_mul]

theorem paddedInformationEq : CTablesSpecs.paddedInformationEqStatement.{u} := by
  intro κ hκ hκ₁ B hB
  filter_upwards [CodingMessage.positionsKnown.{u} κ hκ hκ₁ B hB] with N hpositions
  intro a Ω mΩ M V
  let P := M.toPrefixData
  let letters := CodingObservableSpec.word V (N * scale a)
  let bg := CodingBackgroundSpec.initialInformation P a
  let msg := @CodingBackgroundSpec.message Ω mΩ κ N M V a hκ
  let padded := @CTablesSpecs.paddedMessageValue Ω mΩ M V κ N a hκ
  change bg ⊔ MeasurableSpace.comap padded inferInstance =
    bg ⊔ MeasurableSpace.comap msg inferInstance
  apply le_antisymm
  · refine sup_le le_sup_left (Measurable.comap_le ?_)
    let joined : MeasurableSpace Ω := bg ⊔ MeasurableSpace.comap msg inferInstance
    have hmsg : Measurable[bg ⊔ MeasurableSpace.comap msg inferInstance] msg :=
      (comap_measurable msg).mono le_sup_right le_rfl
    refine Measurable.of_eval fun s => Measurable.of_eval fun l => ?_
    let addr := fun y (j : Fin N) =>
      CodingBackgroundSpec.slotPosition a
        (@CodingBackgroundSpec.samplePhase Ω mΩ P s.val y) j
    have haddr : @Measurable _ _ bg ⊤ addr := @hpositions a Ω mΩ P s
    have hoccupied : MeasurableSet[bg] {y | (addr y l).isSome = true} :=
      haddr (t := {f | (f l).isSome = true}) MeasurableSpace.measurableSet_top
    have hvalue : Measurable[bg ⊔ MeasurableSpace.comap msg inferInstance]
        (fun y => msg y s l) := (hmsg.eval (a := s)).eval (a := l)
    have hle : bg ≤ joined := le_sup_left
    let decidableOccupied : DecidablePred (fun y => (addr y l).isSome = true) :=
      fun _ => inferInstance
    have hp := @Measurable.ite _ _ _ _ _ _ _ decidableOccupied
      (show MeasurableSet[bg ⊔ MeasurableSpace.comap msg inferInstance]
        {y | (addr y l).isSome = true} from hle _ hoccupied)
      (measurable_inr.comp hvalue) (measurable_const (a := Sum.inl ()))
    convert hp using 1
    funext y
    have encode (slot : Option (Fin (N * scale a))) :
        (match slot with
        | none => Sum.inl ()
        | some i => Sum.inr (letters y i)) =
        (if slot.isSome = true then
          Sum.inr (match slot with
            | some i => letters y i
            | none => 0)
        else Sum.inl ()) := by
      cases slot <;> rfl
    exact encode (addr y l)
  · refine sup_le le_sup_left (Measurable.comap_le ?_)
    let joined : MeasurableSpace Ω := bg ⊔ MeasurableSpace.comap padded inferInstance
    have hpadded : Measurable[bg ⊔ MeasurableSpace.comap padded inferInstance] padded :=
      (comap_measurable padded).mono le_sup_right le_rfl
    refine Measurable.of_eval fun s => Measurable.of_eval fun l => ?_
    let decode : Unit ⊕ ℝ → ℝ := Sum.elim (fun _ => 0) id
    have hdecode : Measurable decode := measurable_const.sumElim measurable_id
    have hc := hdecode.comp ((hpadded.eval (a := s)).eval (a := l))
    convert hc using 1
    funext y
    unfold msg padded decode CodingBackgroundSpec.message CTablesSpecs.paddedMessageValue
    simp only [Function.comp_apply]
    cases CodingBackgroundSpec.slotPosition a (@CodingBackgroundSpec.samplePhase Ω mΩ P s.val y) l <;> rfl

end

end ArithmeticShiftLaws.CTables
