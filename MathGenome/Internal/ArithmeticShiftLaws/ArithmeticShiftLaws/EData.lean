import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.EData
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Companion.AnalyticData
import Batteries.Tactic.OpenPrivate

open Filter LocalUniformity

namespace ArithmeticShiftLaws.EData

open ComplexShiftLimits.Companion

noncomputable section

abbrev meanLocalGowers : EDataSpec.meanLocalGowersType := AnalyticDataSpec.meanLocalGowers
abbrev logLog : EDataSpec.logLogType := AnalyticDataSpec.logLog
abbrev roughCutoff : EDataSpec.roughCutoffType := AnalyticDataSpec.roughCutoff
abbrev height : EDataSpec.heightType := AnalyticDataSpec.height
abbrev modelUpper : EDataSpec.modelUpperType := AnalyticDataSpec.modelUpper

abbrev ModelPair : EDataSpec.ModelPairType := LocalUniformity.ModelPair
abbrev AdmissiblePair : EDataSpec.AdmissiblePairType := ModelSpec.AdmissiblePair

def objective : EDataSpec.objectiveType :=
  fun f X ξ t =>
    ‖roughDirichletSeries (roughCutoff X) f.toArithmeticSequence ξ.character
      ((1 + (1 / Real.log (modelUpper X) : ℝ) : ℝ) + (t : ℂ) * Complex.I)‖

abbrev TieRule : EDataSpec.TieRuleType := AnalyticDataSpec.TieRule
abbrev IsTieRule : EDataSpec.IsTieRuleType := AnalyticDataSpec.IsTieRule

abbrev coefficient : EDataSpec.coefficientType := ModelSpec.coefficient
abbrev model : EDataSpec.modelType := ModelSpec.model
abbrev remainder : EDataSpec.remainderType := AnalyticDataSpec.remainder

abbrev roughPrimeDistance : EDataSpec.roughPrimeDistanceType :=
  AnalyticDataSpec.roughPrimeDistance
abbrev roughDistance : EDataSpec.roughDistanceType := AnalyticDataSpec.roughDistance
abbrev roughPairDistance : EDataSpec.roughPairDistanceType := AnalyticDataSpec.roughPairDistance

def RoughSeparation : EDataSpec.RoughSeparationType :=
  ∀ B : ℝ, ∀ᶠ X : ℝ in atTop, ∀ a b : ModelPair,
    AdmissiblePair X a → AdmissiblePair X b →
    (a.xi ≠ b.xi ∨ 1 ≤ |a.tau - b.tau|) → B ≤ roughPairDistance X a b

open private completeExtension_phase from
  MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Companion.AnalyticData

private theorem upstream_objective_eq (f : EDataSpec.CompletePhase) (X : ℝ)
    (ξ : ModelCharacter) (t : ℝ) :
    ModelSpec.objective f.toArithmeticSequence X ξ t = objective f X ξ t := by
  unfold ModelSpec.objective
  rw [completeExtension_phase]
  rfl

theorem isTieRule_iff : EDataSpec.isTieRule_iffStatement := by
  intro select
  unfold EDataSpec.IsTieRule AnalyticDataSpec.IsTieRule
  simp only [ModelSpec.IsChoice, ModelSpec.IsMaximizer, upstream_objective_eq]
  have nonzero (f : EDataSpec.CompletePhase) :
      ¬ ModelSpec.ZeroOnPositive f.toArithmeticSequence :=
    fun h => Circle.coe_ne_zero (f 1) (h 1 Nat.one_pos)
  simp only [nonzero, false_implies, not_false_eq_true, true_implies, true_and]
  rfl

theorem phaseCoefficient : EDataSpec.phaseCoefficientStatement :=
  AnalyticData.phaseCoefficient

end

end ArithmeticShiftLaws.EData
