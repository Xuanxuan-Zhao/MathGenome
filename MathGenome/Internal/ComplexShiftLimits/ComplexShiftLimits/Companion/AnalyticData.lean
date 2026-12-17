import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Companion.AnalyticData
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Model
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.ModelData
import MathGenome.Internal.ShiftLimits.ShiftLimits.Phases.PhaseExtension

namespace ComplexShiftLimits.Companion.AnalyticData

open LocalUniformity
open AnalyticDataSpec
open scoped BigOperators

noncomputable section

def twistPhase : twistPhaseType :=
  fun χ t => ResidueSpec.characterStar χ * ShiftSpec.twist t

def primeDistance : primeDistanceType :=
  fun Y f g => ShiftSpec.delta (Nat.floor Y) f g

abbrev meanLocalGowers : meanLocalGowersType := SimultaneousModelSpec.meanLocalGowers

abbrev logLog : realScaleType := LocalUniformity.modelLogLog
abbrev roughCutoff : realScaleType := LocalUniformity.modelCutoff
abbrev height : realScaleType := LocalUniformity.modelHeight
abbrev modelUpper : realScaleType := LocalUniformity.modelUpper

abbrev ModelPair : modelPairType := LocalUniformity.ModelPair
abbrev AdmissiblePair : admissiblePairType := ModelSpec.AdmissiblePair
abbrev objective : objectiveType := ModelSpec.objective
abbrev IsChoice : isChoiceType := ModelSpec.IsChoice
abbrev coefficient : coefficientType := ModelSpec.coefficient
abbrev model : sequenceType := ModelSpec.model
abbrev remainder : sequenceType := ModelSpec.remainder

def roughPrimeDistance : roughPrimeDistanceType :=
  fun X f g =>
    ∑ p ∈ (primesUpTo X).filter (fun p : ℕ => roughCutoff X < (p : ℝ)),
      ‖f p - g p‖ ^ 2 / (p : ℝ)

def roughDistance : roughDistanceType :=
  fun X f a => roughPrimeDistance X f (characterTwist a.xi.character a.tau)

def roughPairDistance : roughPairDistanceType :=
  fun X a b => roughDistance X (characterTwist a.xi.character a.tau) b

abbrev TieRule : tieRuleType := ShiftSpec.Phase → ℝ → ModelPair

def IsTieRule : isTieRuleType :=
  fun select =>
    ∀ (f : ShiftSpec.Phase) (X : ℝ), ModelSpec.LargeScale X →
      IsChoice f.toArithmeticSequence X (select f X)

theorem tieRule_exists : tieRuleExistsStatement := by
  obtain ⟨select, hselect⟩ := LocalUniformity.Model.choice_rule
  refine ⟨fun f X => select f.toArithmeticSequence X, ?_⟩
  intro f X hX
  obtain ⟨hmul, hbound, _⟩ := ShiftLimits.Phase.arithmeticSequence_properties f
  exact hselect f.toArithmeticSequence X hbound (fun m n hm hn _ => hmul.2 m n hm hn) hX

private theorem completeExtension_phase (f : ShiftSpec.Phase) :
    completeExtension f.toArithmeticSequence = f.toArithmeticSequence := by
  obtain ⟨hmul, _, _⟩ := ShiftLimits.Phase.arithmeticSequence_properties f
  funext n
  refine Nat.recOnMul
    (motive := fun k => completeExtension f.toArithmeticSequence k = f.toArithmeticSequence k)
    (by simp [completeExtension])
    ((ModelData.completeExtension_one f.toArithmeticSequence).trans hmul.1.symm)
    (fun p hp => ModelData.completeExtension_prime f.toArithmeticSequence p hp) ?_ n
  intro m k hm hk
  rcases m.eq_zero_or_pos with rfl | hmpos
  · simpa only [zero_mul] using hm
  rcases k.eq_zero_or_pos with rfl | hkpos
  · simpa only [mul_zero] using hk
  exact (ModelData.completeExtension_multiplicative f.toArithmeticSequence m k hmpos hkpos).trans
    ((congrArg₂ (· * ·) hm hk).trans (hmul.2 m k hmpos hkpos).symm)

theorem phaseCoefficient : phaseCoefficientStatement := by
  intro f X a
  have hnonzero : ¬ ModelSpec.ZeroOnPositive f.toArithmeticSequence := by
    intro h
    have h₁ := h 1 Nat.one_pos
    simp at h₁
  simp only [AnalyticDataSpec.coefficient, ModelSpec.coefficient, hnonzero, not_false_eq_true,
    true_and, completeExtension_phase]
  rfl

end

end ComplexShiftLimits.Companion.AnalyticData
