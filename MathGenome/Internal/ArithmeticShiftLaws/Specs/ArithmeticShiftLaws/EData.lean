import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.ACubeData
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.APhaseEstimates
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Companion.AnalyticData

open Filter MeasureTheory LocalUniformity
open scoped BigOperators

namespace ArithmeticShiftLaws.EDataSpec

noncomputable section

abbrev CompletePhase := CoreSpec.CompletePhase

/-- The dyadic integral of the individually cube-count-normalized window norms. -/
def meanLocalGowers (s : ℕ) (f : ℕ → ℂ) (X H : ℝ) : ℝ :=
  (∫ x in Set.Icc X (2 * X), ACubeDataSpec.intervalGowersValue s ⟨x, H⟩
    (zeroExtend f) ∂volume) / X

def logLog (X : ℝ) : ℝ := Real.log (Real.log X)
def roughCutoff (X : ℝ) : ℝ := Real.exp (logLog X ^ 2)
def height (X : ℝ) : ℝ := Real.rpow X (logLog X)
def modelUpper (X : ℝ) : ℝ := X * Real.exp (logLog X ^ 5)

abbrev ModelPair := LocalUniformity.ModelPair

/-- The character is primitive by the type of the first component. -/
def AdmissiblePair (X : ℝ) (a : ModelPair) : Prop :=
  (a.xi.character.conductor : ℝ) ≤ Real.sqrt (roughCutoff X) ∧ |a.tau| ≤ height X

/-- On completely multiplicative phases the series uses the original phase values. -/
def objective (f : CompletePhase) (X : ℝ) (ξ : ModelCharacter) (t : ℝ) : ℝ :=
  ‖roughDirichletSeries (roughCutoff X) f.toArithmeticSequence ξ.character
    ((1 + (1 / Real.log (modelUpper X) : ℝ) : ℝ) + (t : ℂ) * Complex.I)‖

abbrev TieRule := CompletePhase → ℝ → ModelPair
abbrev IsTieRule := ComplexShiftLimits.Companion.AnalyticDataSpec.IsTieRule

abbrev coefficient := ModelSpec.coefficient
abbrev model := ModelSpec.model

def remainder (f : ℕ → ℂ) (X : ℝ) (a : ModelPair) : ℕ → ℂ :=
  fun n => f n - coefficient f X a * model f X a n

def roughPrimeDistance (X : ℝ) (f g : ℕ → ℂ) : ℝ :=
  ∑ p ∈ ((Finset.Icc 1 (Nat.floor X)).filter Nat.Prime).filter
      (fun p : ℕ => roughCutoff X < (p : ℝ)),
    ‖f p - g p‖ ^ 2 / (p : ℝ)

def roughDistance (X : ℝ) (f : ℕ → ℂ) (a : ModelPair) : ℝ :=
  roughPrimeDistance X f (characterTwist a.xi.character a.tau)

def roughPairDistance (X : ℝ) (a b : ModelPair) : ℝ :=
  roughDistance X (characterTwist a.xi.character a.tau) b

/-- The threshold for a prescribed squared distance is uniform over both pairs. -/
def RoughSeparation : Prop :=
  ∀ B : ℝ, ∀ᶠ X : ℝ in atTop, ∀ a b : ModelPair,
    AdmissiblePair X a → AdmissiblePair X b →
    (a.xi ≠ b.xi ∨ 1 ≤ |a.tau - b.tau|) → B ≤ roughPairDistance X a b

/-- A selector is a maximizer of the phase objective for each large scale. -/
def isTieRule_iffStatement : Prop :=
  ∀ select : TieRule, IsTieRule select ↔
    ∀ (f : CompletePhase) (X : ℝ), Real.exp 1 ≤ X →
      let a := select f X
      AdmissiblePair X a ∧
        ∀ b : ModelPair, AdmissiblePair X b →
          objective f X b.xi b.tau ≤ objective f X a.xi a.tau

open Classical in
def phaseCoefficientStatement : Prop :=
  ∀ (f : CompletePhase) (X : ℝ) (a : ModelPair),
    coefficient f.toArithmeticSequence X a =
      if |a.tau| ≤ height X / 2 then
        (∑ n ∈ (Finset.Icc 1 (Nat.floor (modelUpper X))).filter
            (fun n => n ∈ roughNumbers (roughCutoff X)),
          f.toArithmeticSequence n * conjugate (characterSequence a.xi.character n) *
            archimedeanTwist (-a.tau) n) /
          ((modelUpper X * ∏ p ∈ primesUpTo (roughCutoff X), (1 - 1 / (p : ℝ)) : ℝ) : ℂ)
      else 0

abbrev meanLocalGowersType := type_of% meanLocalGowers
abbrev logLogType := type_of% logLog
abbrev roughCutoffType := type_of% roughCutoff
abbrev heightType := type_of% height
abbrev modelUpperType := type_of% modelUpper
abbrev ModelPairType := type_of% ModelPair
abbrev AdmissiblePairType := type_of% AdmissiblePair
abbrev objectiveType := type_of% objective
abbrev TieRuleType := type_of% TieRule
abbrev IsTieRuleType := type_of% IsTieRule
abbrev coefficientType := type_of% coefficient
abbrev modelType := type_of% model
abbrev remainderType := type_of% remainder
abbrev roughPrimeDistanceType := type_of% roughPrimeDistance
abbrev roughDistanceType := type_of% roughDistance
abbrev roughPairDistanceType := type_of% roughPairDistance
abbrev RoughSeparationType := type_of% RoughSeparation

end

end ArithmeticShiftLaws.EDataSpec
