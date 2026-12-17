import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.BRiskData
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.BScores
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Companion.RiskData

open MeasureTheory OrdinaryV89

namespace ArithmeticShiftLaws.BRiskData

open ComplexShiftLimits.Companion BRiskDataSpecs

noncomputable section

-- Use the common coding data so the comparison and coding lemmas apply directly.
abbrev offsetLaw : offsetLawType := @offsetLawValue
abbrev windowSampleLaw : windowSampleLawType := @windowSampleLawValue
abbrev window : windowType := @windowValue
abbrev positionScore : positionScoreType := @positionScoreValue
abbrev revealedIndices : revealedIndicesType := @revealedIndicesValue
abbrev finiteInformation : finiteInformationType := @finiteInformationValue
abbrev revelationInformation : revelationInformationType := @revelationInformationValue
abbrev finitePrediction : finitePredictionType := @finitePredictionValue
abbrev finiteRisk : finiteRiskType := @finiteRiskValue
abbrev risk : riskType := @riskValue
abbrev integratedRisk : integratedRiskType := @integratedRiskValue
abbrev scoreLevels : scoreLevelsType := @scoreLevelsValue
abbrev orderedScores : orderedScoresType := @orderedScoresValue
abbrev scoreGroup : scoreGroupType := @scoreGroupValue
abbrev riskDrop : riskDropType := @riskDropValue
abbrev groupPrimes : groupPrimesType := @groupPrimesValue
abbrev markCost : markCostType := @markCostValue
abbrev alphabet : alphabetType := @alphabetValue
abbrev pattern : patternType := @patternValue
abbrev jointMass : jointMassType := @jointMassValue
abbrev tableMean : tableMeanType := @tableMeanValue
abbrev tablePrediction : tablePredictionType := @tablePredictionValue
abbrev tableRisk : tableRiskType := @tableRiskValue
abbrev positivePrimes : positivePrimesType := @positivePrimesValue
abbrev upperMarkLaw : upperMarkLawType := @upperMarkLawValue
abbrev upperMarksLaw : upperMarksLawType := @upperMarksLawValue
abbrev upperMarkExpectation : upperMarkExpectationType := @upperMarkExpectationValue

theorem memWindow : memWindowStatement :=
  RiskData.mem_window

theorem zeroMemWindow : zeroMemWindowStatement :=
  RiskData.zero_mem_window

theorem offsetLawProbability : offsetLawProbabilityStatement :=
  RiskData.offsetLawProbability

theorem windowSampleLawProbability : windowSampleLawProbabilityStatement :=
  RiskData.windowSampleLawProbability

theorem upperMarkLawProbability : upperMarkLawProbabilityStatement :=
  RiskData.upperMarkLawProbability

theorem upperMarksMarginal : upperMarksMarginalStatement :=
  RiskData.upperMarksMarginal

theorem tableVersions : tableVersionsStatement :=
  RiskData.tableVersions

theorem selectedVersions : selectedVersionsStatement :=
  RiskData.selectedVersions

theorem offsetLawEq : offsetLawEqStatement :=
  rfl

theorem positionScoreEq : positionScoreEqStatement :=
  fun _ _ _ _ _ _ => rfl

theorem memRevealedIndices : memRevealedIndicesStatement := by
  intro Ω mΩ P H C w y ξ s i
  exact Finset.mem_filter

theorem markCostZero : markCostZeroStatement := by
  intro Ω mΩ P O H C w p hw y ξ
  exact CodingRisk.markCost_eq_zero_of_nonpos O w p hw.le y ξ

end

end ArithmeticShiftLaws.BRiskData
