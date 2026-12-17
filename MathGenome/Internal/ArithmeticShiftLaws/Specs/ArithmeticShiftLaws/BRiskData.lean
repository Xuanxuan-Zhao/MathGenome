import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.BScores
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Companion.RiskData

open Filter MeasureTheory OrdinaryV89

namespace ArithmeticShiftLaws.BRiskDataSpecs

open ComplexShiftLimits.Companion CodingModelSpec CodingObservableSpec CodingDrawsSpec

noncomputable section

universe u

-- The fixed-set risks use the completed reference measure. The selected
-- version below identifies the resulting risk with the error at each prefix.
abbrev offsetLawType := RiskDataSpec.offsetLawType
abbrev offsetLawValue : offsetLawType := @RiskDataSpec.offsetLawValue

abbrev windowSampleLawType := RiskDataSpec.windowSampleLawType.{u}
abbrev windowSampleLawValue : windowSampleLawType := @RiskDataSpec.windowSampleLawValue

abbrev windowType := RiskDataSpec.windowType.{u}
abbrev windowValue : windowType := @RiskDataSpec.windowValue

abbrev positionScoreType := RiskDataSpec.positionScoreType.{u}
abbrev positionScoreValue : positionScoreType := @RiskDataSpec.positionScoreValue

abbrev revealedIndicesType := RiskDataSpec.revealedIndicesType.{u}
abbrev revealedIndicesValue : revealedIndicesType := @RiskDataSpec.revealedIndicesValue

abbrev finiteInformationType := RiskDataSpec.finiteInformationType.{u}
abbrev finiteInformationValue : finiteInformationType := @RiskDataSpec.finiteInformationValue

abbrev revelationInformationType := RiskDataSpec.revelationInformationType.{u}
abbrev revelationInformationValue : revelationInformationType := @RiskDataSpec.revelationInformationValue

abbrev finitePredictionType := RiskDataSpec.finitePredictionType.{u}
abbrev finitePredictionValue : finitePredictionType := @RiskDataSpec.finitePredictionValue

abbrev finiteRiskType := RiskDataSpec.finiteRiskType.{u}
abbrev finiteRiskValue : finiteRiskType := @RiskDataSpec.finiteRiskValue

abbrev riskType := RiskDataSpec.riskType.{u}
abbrev riskValue : riskType := @RiskDataSpec.riskValue

abbrev integratedRiskType := RiskDataSpec.integratedRiskType.{u}
abbrev integratedRiskValue : integratedRiskType := @RiskDataSpec.integratedRiskValue

abbrev scoreLevelsType := RiskDataSpec.scoreLevelsType.{u}
abbrev scoreLevelsValue : scoreLevelsType := @RiskDataSpec.scoreLevelsValue

abbrev orderedScoresType := RiskDataSpec.orderedScoresType.{u}
abbrev orderedScoresValue : orderedScoresType := @RiskDataSpec.orderedScoresValue

abbrev scoreGroupType := RiskDataSpec.scoreGroupType.{u}
abbrev scoreGroupValue : scoreGroupType := @RiskDataSpec.scoreGroupValue

abbrev riskDropType := RiskDataSpec.riskDropType.{u}
abbrev riskDropValue : riskDropType := @RiskDataSpec.riskDropValue

abbrev groupPrimesType := RiskDataSpec.groupPrimesType.{u}
abbrev groupPrimesValue : groupPrimesType := @RiskDataSpec.groupPrimesValue

abbrev markCostType := RiskDataSpec.markCostType.{u}
abbrev markCostValue : markCostType := @RiskDataSpec.markCostValue

abbrev alphabetType := RiskDataSpec.alphabetType.{u}
abbrev alphabetValue : alphabetType := @RiskDataSpec.alphabetValue

abbrev patternType := RiskDataSpec.patternType.{u}
abbrev patternValue : patternType := @RiskDataSpec.patternValue

abbrev jointMassType := RiskDataSpec.jointMassType.{u}
abbrev jointMassValue : jointMassType := @RiskDataSpec.jointMassValue

abbrev tableMeanType := RiskDataSpec.tableMeanType.{u}
abbrev tableMeanValue : tableMeanType := @RiskDataSpec.tableMeanValue

abbrev tablePredictionType := RiskDataSpec.tablePredictionType.{u}
abbrev tablePredictionValue : tablePredictionType := @RiskDataSpec.tablePredictionValue

abbrev tableRiskType := RiskDataSpec.tableRiskType.{u}
abbrev tableRiskValue : tableRiskType := @RiskDataSpec.tableRiskValue

abbrev positivePrimesType := RiskDataSpec.positivePrimesType.{u}
abbrev positivePrimesValue : positivePrimesType := @RiskDataSpec.positivePrimesValue

abbrev upperMarkLawType := RiskDataSpec.upperMarkLawType
abbrev upperMarkLawValue : upperMarkLawType := @RiskDataSpec.upperMarkLawValue

abbrev upperMarksLawType := RiskDataSpec.upperMarksLawType
abbrev upperMarksLawValue : upperMarksLawType := @RiskDataSpec.upperMarksLawValue

abbrev upperMarkExpectationType := RiskDataSpec.upperMarkExpectationType
abbrev upperMarkExpectationValue : upperMarkExpectationType := @RiskDataSpec.upperMarkExpectationValue

def memWindowStatement : Prop := RiskDataSpec.mem_window.{u}
def zeroMemWindowStatement : Prop := RiskDataSpec.zero_mem_window.{u}
def offsetLawProbabilityStatement : Prop := RiskDataSpec.offsetLawProbability
def windowSampleLawProbabilityStatement : Prop := RiskDataSpec.windowSampleLawProbability.{u}
def upperMarkLawProbabilityStatement : Prop := RiskDataSpec.upperMarkLawProbability
def upperMarksMarginalStatement : Prop := RiskDataSpec.upperMarksMarginal
def tableVersionsStatement : Prop := RiskDataSpec.tableVersions.{u}
def selectedVersionsStatement : Prop := RiskDataSpec.selectedVersions.{u}

/-- The offset in the window is the same draw used in the multiplier experiment. -/
def offsetLawEqStatement : Prop :=
  offsetLawValue = BScoresSpecs.windowOffsetLawValue

/-- Scores use the signed integer translate of the common profinite residue. -/
def positionScoreEqStatement : Prop :=
  ∀ {Ω : Type u} [MeasurableSpace Ω] (P : BPrefixModelSpecs.prefixModelValue Ω)
    (H : ℕ) (C : ℝ) (w : BScoresSpecs.marksValue H C) (y : Ω) (i : ℤ),
    positionScoreValue P H C w y i =
      BScoresSpecs.scoreValue H C w (ResidueSpecs.translateValue i (P.z y))

/-- A symbol is revealed exactly on the intersection of the window and the upper score set. -/
def memRevealedIndicesStatement : Prop :=
  ∀ {Ω : Type u} [MeasurableSpace Ω] (P : BPrefixModelSpecs.prefixModelValue Ω)
    (H : ℕ) (C : ℝ) (w : BScoresSpecs.marksValue H C) (y : Ω) (ξ s : ℝ) (i : ℤ),
    i ∈ revealedIndicesValue P H C w y ξ s ↔
      i ∈ windowValue P H y ξ ∧ s ≤ positionScoreValue P H C w y i

def markCostZeroStatement : Prop :=
  ∀ {Ω : Type u} [MeasurableSpace Ω] {P : PrefixModel Ω} (O : Observable P)
    {H : ℕ} {C : ℝ} (w : Marks H C) (p : pool H C),
    w p = 0 → ∀ (y : Ω) (ξ : ℝ), markCostValue O H C w p y ξ = 0

end

end ArithmeticShiftLaws.BRiskDataSpecs
