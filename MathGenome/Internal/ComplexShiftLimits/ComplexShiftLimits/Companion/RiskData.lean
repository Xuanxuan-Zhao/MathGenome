import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Companion.RiskData
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingVersions

open MeasureTheory OrdinaryV89

namespace ComplexShiftLimits.Companion.RiskData

open CodingDrawsSpec RiskDataSpec

noncomputable section

/-! Use the common coding definitions so that the conditional-risk and
mark-replacement estimates apply to these objects directly. -/

abbrev offsetLaw : offsetLawType := CodingRiskSpec.offsetLaw
abbrev windowSampleLaw : windowSampleLawType := @CodingRiskSpec.windowSampleLaw
abbrev window : windowType := @CodingRiskSpec.window
abbrev positionScore : positionScoreType := @CodingRiskSpec.positionScore
abbrev revealedIndices : revealedIndicesType := @CodingRiskSpec.revealedIndices
abbrev finiteInformation : finiteInformationType := @CodingRiskSpec.finiteInformation
abbrev revelationInformation : revelationInformationType := @CodingRiskSpec.revelationInformation
abbrev finitePrediction : finitePredictionType := @CodingRiskSpec.finitePrediction
abbrev finiteRisk : finiteRiskType := @CodingRiskSpec.finiteRisk
abbrev risk : riskType := @CodingRiskSpec.risk
abbrev integratedRisk : integratedRiskType := @CodingRiskSpec.integratedRisk
abbrev scoreLevels : scoreLevelsType := @CodingRiskSpec.scoreLevels
abbrev orderedScores : orderedScoresType := @CodingRiskSpec.orderedScores
abbrev scoreGroup : scoreGroupType := @CodingRiskSpec.scoreGroup
abbrev riskDrop : riskDropType := @CodingRiskSpec.riskDrop
abbrev groupPrimes : groupPrimesType := @CodingRiskSpec.groupPrimes
abbrev markCost : markCostType := @CodingRiskSpec.markCost
abbrev alphabet : alphabetType := @CodingVersionsSpec.alphabet
abbrev pattern : patternType := @CodingVersionsSpec.pattern
abbrev jointMass : jointMassType := @CodingVersionsSpec.jointMass
abbrev tableMean : tableMeanType := @CodingVersionsSpec.tableMean
abbrev tablePrediction : tablePredictionType := @CodingVersionsSpec.tablePrediction
abbrev tableRisk : tableRiskType := @CodingVersionsSpec.tableRisk
abbrev positivePrimes : positivePrimesType := @CodingVersionsSpec.positivePrimes
abbrev upperMarkLaw : upperMarkLawType := CodingMarkChangeSpec.upperMarkLaw
abbrev upperMarksLaw : upperMarksLawType := CodingMarkChangeSpec.upperMarksLaw

/-- The expectation for the experiment with one mark drawn on the upper half. -/
def upperMarkExpectation : upperMarkExpectationType :=
  fun H C₀ D₀ p F => ∫ w, F w ∂upperMarksLaw H C₀ D₀ p

theorem mem_window : RiskDataSpec.mem_window :=
  CodingRisk.mem_window

theorem zero_mem_window : RiskDataSpec.zero_mem_window :=
  CodingRisk.zero_mem_window

theorem tableVersions : RiskDataSpec.tableVersions :=
  CodingVersions.tableVersions

theorem selectedVersions : RiskDataSpec.selectedVersions :=
  CodingVersions.selectedVersions

theorem offsetLawProbability : RiskDataSpec.offsetLawProbability :=
  CodingRisk.offsetLaw_probability

theorem upperMarkLawProbability : RiskDataSpec.upperMarkLawProbability := by
  change IsProbabilityMeasure CodingMarkChangeSpec.upperMarkLaw
  constructor
  rw [CodingMarkChangeSpec.upperMarkLaw, Measure.smul_apply,
    Measure.restrict_apply_univ, Real.volume_Icc]
  change 2 * ENNReal.ofReal (1 - 1 / 2) = 1
  have htwo : (2 : ENNReal) = ENNReal.ofReal 2 := by norm_num
  rw [htwo, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

theorem windowSampleLawProbability : RiskDataSpec.windowSampleLawProbability := by
  intro Ω _ P k H C₀ D₀ hθ
  let : IsProbabilityMeasure (P.M k) := P.probability k
  let : IsProbabilityMeasure CodingRiskSpec.offsetLaw := CodingRisk.offsetLaw_probability
  let : ∀ _ : pool H C₀, IsProbabilityMeasure (singleMarkLaw H D₀) :=
    fun _ => CodingDraws.singleMarkLawProbability H D₀ hθ
  change IsProbabilityMeasure
    ((P.M k).prod ((Measure.pi (fun _ : pool H C₀ => singleMarkLaw H D₀)).prod
      CodingRiskSpec.offsetLaw))
  infer_instance

theorem upperMarksMarginal : RiskDataSpec.upperMarksMarginal := by
  intro H C₀ D₀ p q hθ
  classical
  let μ : pool H C₀ → Measure ℝ :=
    fun r => if r = p then upperMarkLaw else singleMarkLaw H D₀
  let : ∀ r, IsProbabilityMeasure (μ r) := fun r => by
    by_cases hr : r = p
    · rw [show μ r = upperMarkLaw by simp [μ, hr]]
      exact upperMarkLawProbability
    · simpa [μ, hr] using CodingDraws.singleMarkLawProbability H D₀ hθ
  change Measure.map (fun w : Marks H C₀ => w q) (Measure.pi μ) = μ q
  exact (measurePreserving_eval μ q).map_eq

end

end ComplexShiftLimits.Companion.RiskData
