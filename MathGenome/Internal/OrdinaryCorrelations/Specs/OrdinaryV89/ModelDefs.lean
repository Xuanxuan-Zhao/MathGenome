import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CharacterDefs
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Model

open scoped BigOperators
open Filter
open LocalUniformity (ModelCharacter ModelPair modelLog modelCutoff modelHeight modelUpper
  modelUpperLog roughDensity roughNumbers smoothNumbers roughCoefficients roughDirichletSeries
  archimedeanTwist completeExtension)

namespace OrdinaryV89.ModelDefsSpec

noncomputable section

open LocalUniformity.ModelSpec (LargeScale zeroPair objective AdmissiblePair IsMaximizer IsChoice
  coefficient model complete remainder)

def scaleType := ℝ → ℝ
def numberSetType := ℝ → Set ℕ
def characterType := Type
def pairType := Type
def modelCharacterValue : Type := ModelCharacter
def modelPairValue : Type := ModelPair
def roughDistanceSqType :=
  ℝ → ℝ → ArithmeticSequence → ∀ {q : ℕ} [NeZero q], DirichletCharacter ℂ q → ℝ → ℝ
def roughCoefficientsType :=
  ℝ → ArithmeticSequence → ∀ {q : ℕ} [NeZero q], DirichletCharacter ℂ q → ArithmeticSequence
def roughDirichletSeriesType :=
  ℝ → ArithmeticSequence → ∀ {q : ℕ} [NeZero q], DirichletCharacter ℂ q → ℂ → ℂ
def completeExtensionType := ArithmeticSequence → ArithmeticSequence
def modelSequenceType :=
  ℝ → ArithmeticSequence → ∀ {q : ℕ} [NeZero q], DirichletCharacter ℂ q → ℝ → ArithmeticSequence

def largeScaleType := ℝ → Prop
def zeroPairType := ModelPair
def objectiveType := ArithmeticSequence → ℝ → ModelCharacter → ℝ → ℝ
def admissiblePairType := ℝ → ModelPair → Prop
def choicePredicateType := ArithmeticSequence → ℝ → ModelPair → Prop
def coefficientType := ArithmeticSequence → ℝ → ModelPair → ℂ
def sequenceType := ArithmeticSequence → ℝ → ModelPair → ArithmeticSequence

/-! Expected values use the canonical MathGenome definitions. -/

def modelLogValue : scaleType := LocalUniformity.modelLog
def modelLogLogValue : scaleType := LocalUniformity.modelLogLog
def modelCutoffValue : scaleType := LocalUniformity.modelCutoff
def modelHeightValue : scaleType := LocalUniformity.modelHeight
def modelLowerValue : scaleType := LocalUniformity.modelLower
def modelUpperValue : scaleType := LocalUniformity.modelUpper
def modelUpperLogValue : scaleType := LocalUniformity.modelUpperLog
def modelDivisorCutoffValue : scaleType := LocalUniformity.modelDivisorCutoff
def roughDensityValue : scaleType := LocalUniformity.roughDensity
def smoothNumbersValue : numberSetType := LocalUniformity.smoothNumbers
def roughNumbersValue : numberSetType := LocalUniformity.roughNumbers
def roughDistanceSqValue : roughDistanceSqType := @LocalUniformity.roughDistanceSq
def roughCoefficientsValue : roughCoefficientsType := @LocalUniformity.roughCoefficients
def roughDirichletSeriesValue : roughDirichletSeriesType := @LocalUniformity.roughDirichletSeries
def completeExtensionValue : completeExtensionType := LocalUniformity.completeExtension
def modelSequenceValue : modelSequenceType := @LocalUniformity.modelSequence
def completeModelValue : modelSequenceType := @LocalUniformity.completeModel
def largeScaleValue : largeScaleType := LocalUniformity.ModelSpec.LargeScale
def zeroPairValue : zeroPairType := LocalUniformity.ModelSpec.zeroPair
def objectiveValue : objectiveType := LocalUniformity.ModelSpec.objective
def admissiblePairValue : admissiblePairType := LocalUniformity.ModelSpec.AdmissiblePair
def isMaximizerValue : choicePredicateType := LocalUniformity.ModelSpec.IsMaximizer
def isChoiceValue : choicePredicateType := LocalUniformity.ModelSpec.IsChoice
def coefficientValue : coefficientType := LocalUniformity.ModelSpec.coefficient
def modelValue : sequenceType := LocalUniformity.ModelSpec.model
def completeValue : sequenceType := LocalUniformity.ModelSpec.complete
def remainderValue : sequenceType := LocalUniformity.ModelSpec.remainder

/-- The model cutoff outgrows every fixed power of the logarithm. -/
def cutoffEventuallyGtStatement : Prop :=
  ∀ A : ℝ, ∀ᶠ X : ℝ in atTop, (modelLog X) ^ A < modelCutoff X

def oneSmoothStatement : Prop := ∀ R : ℝ, 1 ∈ smoothNumbers R
def oneRoughStatement : Prop := ∀ R : ℝ, 1 ∈ roughNumbers R

/-- The zero-extended summand expresses the sum over positive rough integers. -/
def roughDirichletSeriesStatement : Prop :=
  ∀ (R : ℝ) (b : ArithmeticSequence) {q : ℕ} [NeZero q]
    (ψ : DirichletCharacter ℂ q) (z : ℂ),
    OneBounded b → 1 < z.re →
      HasSum (fun n : ℕ => roughCoefficients R b ψ n * (n : ℂ) ^ (-z))
        (roughDirichletSeries R b ψ z)

def completeExtensionStatement : Prop :=
  ∀ f : ArithmeticSequence,
    CompletelyMultiplicative (completeExtension f) ∧
      (∀ p : ℕ, p.Prime → completeExtension f p = f p) ∧
      (OneBounded f → OneBounded (completeExtension f))

def maximizerExistsStatement : Prop :=
  ∀ (f : ArithmeticSequence) (X : ℝ),
    OneBounded f → Multiplicative f → LargeScale X → ∃ a, IsMaximizer f X a

def choiceExistsStatement : Prop :=
  ∀ (f : ArithmeticSequence) (X : ℝ),
    OneBounded f → (Multiplicative f ∨ ZeroOnPositive f) → LargeScale X → ∃ a, IsChoice f X a

/-- A tie-breaking rule uses only the input function and scale. -/
def choiceRuleStatement : Prop :=
  ∃ select : ArithmeticSequence → ℝ → ModelPair,
    ∀ (f : ArithmeticSequence) (X : ℝ),
      OneBounded f → (Multiplicative f ∨ ZeroOnPositive f) → LargeScale X →
        IsChoice f X (select f X)

/-- Each maximizer is allowed for a normalized input. -/
def isChoiceIffMaximizerStatement : Prop :=
  ∀ (f : ArithmeticSequence) (X : ℝ) (a : ModelPair),
    Multiplicative f → (IsChoice f X a ↔ IsMaximizer f X a)

/-- The central frequency branch uses the real upper endpoint and rough density. -/
def coefficientCentralStatement : Prop := by
  classical
  exact ∀ (f : ArithmeticSequence) (X : ℝ) (a : ModelPair),
    Multiplicative f → |a.tau| ≤ modelHeight X / 2 →
      coefficient f X a =
        (∑ n ∈ (prefixIndices (modelUpper X)).filter
            (fun n => n ∈ roughNumbers (modelCutoff X)),
          completeExtension f n * star (characterSequence a.xi.character n) *
            archimedeanTwist (-a.tau) n) /
        ((modelUpper X * roughDensity (modelCutoff X) : ℝ) : ℂ)

def coefficientOuterStatement : Prop :=
  ∀ (f : ArithmeticSequence) (X : ℝ) (a : ModelPair),
    modelHeight X / 2 < |a.tau| → coefficient f X a = 0

def modelMultiplicativeStatement : Prop :=
  ∀ (f : ArithmeticSequence) (X : ℝ) (a : ModelPair),
    Multiplicative (model f X a) ∧ CompletelyMultiplicative (complete f X a)

def modelOneBoundedStatement : Prop :=
  ∀ (f : ArithmeticSequence) (X : ℝ) (a : ModelPair),
    OneBounded f → OneBounded (model f X a) ∧ OneBounded (complete f X a)

def modelPrimePowStatement : Prop :=
  ∀ (f : ArithmeticSequence) (X : ℝ) (a : ModelPair) (p k : ℕ),
    Multiplicative f → p.Prime → 0 < k →
      model f X a (p ^ k) =
        if (p : ℝ) ≤ modelCutoff X then f (p ^ k)
        else characterTwist a.xi.character a.tau p ^ k

def completeModelPrimePowStatement : Prop :=
  ∀ (f : ArithmeticSequence) (X : ℝ) (a : ModelPair) (p k : ℕ), p.Prime →
    complete f X a (p ^ k) = model f X a p ^ k

def smallPrimeAgreementStatement : Prop :=
  ∀ (f : ArithmeticSequence) (X : ℝ) (a : ModelPair) (p : ℕ),
    Multiplicative f → p.Prime → (p : ℝ) ≤ modelCutoff X →
      completeExtension f p = f p ∧ model f X a p = f p ∧ complete f X a p = f p

def zeroModelStatement : Prop :=
  ∀ (f : ArithmeticSequence) (X : ℝ) (a : ModelPair),
    ZeroOnPositive f → IsChoice f X a →
      a = zeroPair ∧ coefficient f X a = 0 ∧ model f X a = 1 ∧ complete f X a = 1 ∧
        ZeroOnPositive (remainder f X a)

/-- The central branch permits the local maximization test in the v89 supplement. -/
def centeredMaximizerStatement : Prop :=
  ∀ (f : ArithmeticSequence) (X : ℝ) (a : ModelPair),
    IsMaximizer f X a → |a.tau| ≤ modelHeight X / 2 →
    modelUpperLog X ≤ modelHeight X / 2 →
      ∀ u : ℝ, |u - a.tau| ≤ modelUpperLog X → objective f X a.xi u ≤ objective f X a.xi a.tau

end
end OrdinaryV89.ModelDefsSpec
