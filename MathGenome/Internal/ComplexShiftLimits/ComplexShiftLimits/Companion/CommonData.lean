import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Companion.CommonData
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingRows
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingTests

open MeasureTheory OrdinaryV89
open scoped BigOperators

namespace ComplexShiftLimits.Companion.CommonData

noncomputable section

abbrev TestFamily : CommonDataSpec.testFamilyType := OrdinaryV89.TestFamily

abbrev phase : CommonDataSpec.phaseType := @CodingRowsSpec.phase
abbrev rowIndices : CommonDataSpec.rowIndicesType := @CodingRowsSpec.rowIndices
abbrev phaseIndices : CommonDataSpec.phaseIndicesType := @CodingRowsSpec.phaseIndices
abbrev rowAverage : CommonDataSpec.rowAverageType := @CodingRowsSpec.rowAverage
abbrev phaseAverage : CommonDataSpec.phaseAverageType := @CodingRowsSpec.phaseAverage
abbrev intervalAverage : CommonDataSpec.intervalAverageType := @CodingRowsSpec.intervalAverage
abbrev divisibilityWeight : CommonDataSpec.divisibilityWeightType := @CodingRowsSpec.divisibilityWeight
abbrev primeWeight : CommonDataSpec.primeWeightType := @CodingRowsSpec.primeWeight

abbrev dyadic : CommonDataSpec.dyadicType := @CodingTestsSpec.dyadic
abbrev validBase : CommonDataSpec.validBaseType := @CodingTestsSpec.validBase
abbrev validDilates : CommonDataSpec.validDilatesType := @CodingTestsSpec.validDilates
abbrev intervalPrimes : CommonDataSpec.intervalPrimesType := @CodingTestsSpec.intervalPrimes
abbrev testPrimes : CommonDataSpec.testPrimesType := @CodingTestsSpec.testPrimes
abbrev testDilates : CommonDataSpec.testDilatesType := @CodingTestsSpec.testDilates
abbrev uniformAverage : CommonDataSpec.uniformAverageType := @CodingTestsSpec.uniformAverage
abbrev starredLength : CommonDataSpec.starredLengthType := @CodingTestsSpec.starredLength
abbrev starredRowAverage : CommonDataSpec.starredRowAverageType := @CodingTestsSpec.starredRowAverage
abbrev starredIntervalAverage : CommonDataSpec.starredIntervalAverageType := @CodingTestsSpec.starredIntervalAverage

abbrev longCutoff : CommonDataSpec.longCutoffType := @CodingBackgroundSpec.longCutoff

abbrev shortCutoff : CommonDataSpec.shortCutoffType := @CodingLiftSpec.shortCutoff
abbrev Auxiliary : CommonDataSpec.auxiliaryType := @CodingLiftSpec.Auxiliary
abbrev auxiliaryLaw : CommonDataSpec.auxiliaryLawType := @CodingLiftSpec.auxiliaryLaw

abbrev LongWord : CommonDataSpec.longWordType := @CodingRemoveWeightSpec.LongWord
abbrev ShortWord : CommonDataSpec.shortWordType := @CodingRemoveWeightSpec.ShortWord

abbrev testPrimesAt : CommonDataSpec.testPrimesAtType := @CodingMessageSpec.testPrimesAt
abbrev testPhases : CommonDataSpec.testPhasesType := @CodingMessageSpec.testPhases
abbrev alphabet : CommonDataSpec.alphabetType := @CodingMessageSpec.alphabet

abbrev shortLaw : CommonDataSpec.shortLawType := @CodingCommonSpec.shortLaw
abbrev background : CommonDataSpec.backgroundType := @CodingCommonSpec.background
abbrev shortMessage : CommonDataSpec.shortMessageType := @CodingCommonSpec.shortMessage
abbrev Prediction : CommonDataSpec.predictionType := @CodingCommonSpec.Prediction
abbrev familyError : CommonDataSpec.familyErrorType := @CodingCommonSpec.familyError

abbrev longLength : CommonDataSpec.longLengthType := fun P N => N * P

theorem rowIndicesAtPhase : CommonDataSpec.rowIndicesAtPhaseStatement := CodingRows.rowIndicesAtPhase
theorem rowAverageAtPhase : CommonDataSpec.rowAverageAtPhaseStatement := CodingRows.rowAverageAtPhase
theorem divisibilityWeightOne : CommonDataSpec.divisibilityWeightOneStatement := CodingRows.divisibilityWeightOne
theorem memIntervalPrimes : CommonDataSpec.memIntervalPrimesStatement := CodingTests.memIntervalPrimes
theorem testPrimesNonempty : CommonDataSpec.testPrimesNonemptyStatement := CodingTests.testPrimesNonempty
theorem testPrimesDisjoint : CommonDataSpec.testPrimesDisjointStatement := CodingTests.testPrimesDisjoint
theorem testDilatesValid : CommonDataSpec.testDilatesValidStatement := CodingTests.testDilatesValid
theorem starredLengthPos : CommonDataSpec.starredLengthPosStatement := CodingTests.starredLengthPos

theorem rowAverageEqWeighted : CommonDataSpec.rowAverageEqWeightedStatement := by
  classical
  intro K _ L s _ _ z F
  rw [CodingRowsSpec.rowAverage, CodingRowsSpec.rowIndices, CodingRowsSpec.intervalAverage,
    Finset.sum_filter]
  simp only [CodingRowsSpec.divisibilityWeight, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  split
  · rw [div_eq_mul_inv, one_div]
    ac_rfl
  · simp

theorem rowAverageEmpty : CommonDataSpec.rowAverageEmptyStatement := by
  intro K _ L s _ _ z F h
  simp [CodingRowsSpec.rowAverage, h]

theorem primeWeightEqUniformAverage : CommonDataSpec.primeWeightEqUniformAverageStatement := by
  intro K _ F hF z
  have hz : z + ((0 : ℕ) : ProfiniteInt) = z := by
    rw [Nat.cast_zero, add_zero]
  simp only [CodingRowsSpec.primeWeight, CodingTestsSpec.uniformAverage,
    CodingRowsSpec.divisibilityWeight]
  apply congrArg (fun t : K => (1 / (F.card : K)) * t)
  apply Finset.sum_congr rfl
  intro p _
  rw [hz]

theorem longCutoffEqScaleCutoff : CommonDataSpec.longCutoffEqScaleCutoffStatement := by
  intro κ N a T hP
  rfl

theorem shortLawProbability : CommonDataSpec.shortLawProbabilityStatement := by
  intro Ω _ M κ N L O B a hκ g
  let := g.auxiliary_probability
  let := M.probability (CodingLiftSpec.shortCutoff a)
  unfold CodingCommonSpec.shortLaw
  infer_instance

theorem shortMessageFiniteRange : CommonDataSpec.shortMessageFiniteRangeStatement := by
  intro Ω _ M κ N L O B a hκ g
  apply (CodingMessageSpec.alphabet O a hκ).finite_toSet.subset
  rintro _ ⟨x, rfl⟩
  exact g.message_mem x

end

end ComplexShiftLimits.Companion.CommonData
