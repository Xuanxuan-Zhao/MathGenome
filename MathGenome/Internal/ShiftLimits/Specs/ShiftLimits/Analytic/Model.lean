import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Model
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ArithDefs

open Filter
open LocalUniformity
open LocalUniformity.ModelSpec

namespace ShiftLimits.Analytic.ModelSpec

noncomputable section

def scaleType := ℝ → ℝ
def numberSetType := ℝ → Set ℕ
def sequenceType := ArithmeticSequence → ArithmeticSequence
def roughCoefficientsType :=
  ℝ → ArithmeticSequence → ∀ {q : ℕ} [NeZero q], DirichletCharacter ℂ q → ArithmeticSequence
def seriesType :=
  ℝ → ArithmeticSequence → ∀ {q : ℕ} [NeZero q], DirichletCharacter ℂ q → ℂ → ℂ
def scaleDomainType := ℝ → Prop
def pairType := ModelPair
def objectiveType := ArithmeticSequence → ℝ → ModelCharacter → ℝ → ℝ
def admissibilityType := ℝ → ModelPair → Prop
def choiceType := ArithmeticSequence → ℝ → ModelPair → Prop
def coefficientType := ArithmeticSequence → ℝ → ModelPair → ℂ
def modelType := ArithmeticSequence → ℝ → ModelPair → ArithmeticSequence

def logValue : scaleType := fun X => Real.log X
def logLogValue : scaleType := fun X => Real.log (Real.log X)
def cutoffValue : scaleType := fun X => Real.exp (Real.log (Real.log X) ^ 2)
def heightValue : scaleType := fun X => Real.rpow X (Real.log (Real.log X))
def lowerValue : scaleType := fun X => X * Real.exp (-(Real.log (Real.log X) ^ 5))
def upperValue : scaleType := fun X => X * Real.exp (Real.log (Real.log X) ^ 5)
def upperLogValue : scaleType := fun X => Real.log (X * Real.exp (Real.log (Real.log X) ^ 5))
def divisorCutoffValue : scaleType := fun X => Real.exp (Real.log (Real.log X) ^ 4)
def densityValue : scaleType := fun R => ∏ p ∈ primesUpTo R, (1 - 1 / (p : ℝ))
def roughValue : numberSetType := fun R =>
  {n | 0 < n ∧ ∀ p ∈ n.primeFactors, R < (p : ℝ)}
def smoothValue : numberSetType := fun R =>
  {n | 0 < n ∧ ∀ p ∈ n.primeFactors, (p : ℝ) ≤ R}
def extensionValue : sequenceType := fun f n => ∏ p ∈ n.primeFactors, f p ^ n.factorization p

open Classical in
def roughCoefficientsValue : roughCoefficientsType := fun R b {_} [_] ψ n =>
  if n ∈ roughNumbers R then b n * star (characterSequence ψ n) else 0

def seriesValue : seriesType := fun R b {_} [_] ψ z => LSeries (roughCoefficients R b ψ) z
def largeScaleValue : scaleDomainType := fun X => Real.exp 1 ≤ X
def zeroPairValue : pairType := ⟨⟨1, 1, DirichletCharacter.isPrimitive_one_level_one⟩, 0⟩
def objectiveValue : objectiveType := fun f X ψ v =>
  ‖roughDirichletSeries (modelCutoff X) (completeExtension f) ψ.character
    ((1 + (1 / modelUpperLog X : ℝ) : ℝ) + (v : ℂ) * Complex.I)‖
def admissibilityValue : admissibilityType := fun X a =>
  (a.xi.character.conductor : ℝ) ≤ Real.sqrt (modelCutoff X) ∧ |a.tau| ≤ modelHeight X
def maximizerValue : choiceType := fun f X a =>
  AdmissiblePair X a ∧ ∀ b, AdmissiblePair X b →
    objective f X b.xi b.tau ≤ objective f X a.xi a.tau
def choiceValue : choiceType := fun f X a =>
  (ZeroOnPositive f → a = zeroPair) ∧ (¬ ZeroOnPositive f → IsMaximizer f X a)
def coefficientValue : coefficientType := coefficient
def modelValue : modelType := model
def completeValue : modelType := complete

def cutoffEventuallyGtStatement : Prop :=
  ∀ A : ℝ, ∀ᶠ X : ℝ in atTop, Real.rpow (modelLog X) A < modelCutoff X

def oneRoughStatement : Prop := ∀ R : ℝ, 1 ∈ roughNumbers R
def oneSmoothStatement : Prop := ∀ R : ℝ, 1 ∈ smoothNumbers R

def roughSeriesStatement : Prop :=
  ∀ (R : ℝ) (b : ArithmeticSequence) {q : ℕ} [NeZero q]
    (ψ : DirichletCharacter ℂ q) (z : ℂ), OneBounded b → 1 < z.re →
      HasSum (fun n : ℕ => roughCoefficients R b ψ n * (n : ℂ) ^ (-z))
        (roughDirichletSeries R b ψ z) ∧
      Summable (fun n : ℕ => ‖roughCoefficients R b ψ n * (n : ℂ) ^ (-z)‖)

def completeExtensionStatement : Prop :=
  ∀ f : ArithmeticSequence,
    OrdinaryV89.CompletelyMultiplicative (completeExtension f) ∧
      (∀ p : ℕ, p.Prime → completeExtension f p = f p) ∧
      (OneBounded f → OneBounded (completeExtension f))

def maximizerExistsStatement : Prop :=
  ∀ (f : ArithmeticSequence) (X : ℝ),
    OneBounded f → OrdinaryV89.Multiplicative f → LargeScale X → ∃ a, IsMaximizer f X a

def choiceRuleStatement : Prop :=
  ∃ select : ArithmeticSequence → ℝ → ModelPair,
    ∀ (f : ArithmeticSequence) (X : ℝ),
      OneBounded f → (OrdinaryV89.Multiplicative f ∨ ZeroOnPositive f) → LargeScale X →
        IsChoice f X (select f X)

def isChoiceIffMaximizerStatement : Prop :=
  ∀ (f : ArithmeticSequence) (X : ℝ) (a : ModelPair),
    OrdinaryV89.Multiplicative f → (IsChoice f X a ↔ IsMaximizer f X a)

open Classical in
def coefficientCentralStatement : Prop :=
  ∀ (f : ArithmeticSequence) (X : ℝ) (a : ModelPair),
    OrdinaryV89.Multiplicative f → |a.tau| ≤ modelHeight X / 2 →
      coefficient f X a =
        (∑ n ∈ (OrdinaryV89.prefixIndices (modelUpper X)).filter
            (fun n => n ∈ roughNumbers (modelCutoff X)),
          completeExtension f n * star (characterSequence a.xi.character n) *
            archimedeanTwist (-a.tau) n) /
        ((modelUpper X * roughDensity (modelCutoff X) : ℝ) : ℂ)

def coefficientOuterStatement : Prop :=
  ∀ (f : ArithmeticSequence) (X : ℝ) (a : ModelPair),
    modelHeight X / 2 < |a.tau| → coefficient f X a = 0

def modelMultiplicativeStatement : Prop :=
  ∀ (f : ArithmeticSequence) (X : ℝ) (a : ModelPair),
    OrdinaryV89.Multiplicative (model f X a) ∧
      OrdinaryV89.CompletelyMultiplicative (complete f X a)

def modelOneBoundedStatement : Prop :=
  ∀ (f : ArithmeticSequence) (X : ℝ) (a : ModelPair),
    OneBounded f → OneBounded (model f X a) ∧ OneBounded (complete f X a)

def modelPrimePowStatement : Prop :=
  ∀ (f : ArithmeticSequence) (X : ℝ) (a : ModelPair) (p k : ℕ),
    OrdinaryV89.Multiplicative f → p.Prime → 0 < k →
      model f X a (p ^ k) =
        if (p : ℝ) ≤ modelCutoff X then f (p ^ k)
        else (characterSequence a.xi.character p * archimedeanTwist a.tau p) ^ k

def completeModelPrimePowStatement : Prop :=
  ∀ (f : ArithmeticSequence) (X : ℝ) (a : ModelPair) (p k : ℕ),
    p.Prime → complete f X a (p ^ k) = model f X a p ^ k

def smallPrimeAgreementStatement : Prop :=
  ∀ (f : ArithmeticSequence) (X : ℝ) (a : ModelPair) (p : ℕ),
    OrdinaryV89.Multiplicative f → p.Prime → (p : ℝ) ≤ modelCutoff X →
      completeExtension f p = f p ∧ model f X a p = f p ∧ complete f X a p = f p

def zeroModelStatement : Prop :=
  ∀ (f : ArithmeticSequence) (X : ℝ) (a : ModelPair),
    ZeroOnPositive f → IsChoice f X a →
      a = zeroPair ∧ coefficient f X a = 0 ∧ model f X a = 1 ∧ complete f X a = 1 ∧
        ZeroOnPositive (remainder f X a)

def centeredMaximizerStatement : Prop :=
  ∀ (f : ArithmeticSequence) (X : ℝ) (a : ModelPair),
    IsMaximizer f X a → |a.tau| ≤ modelHeight X / 2 →
    modelUpperLog X ≤ modelHeight X / 2 →
      ∀ u : ℝ, |u - a.tau| ≤ modelUpperLog X → objective f X a.xi u ≤ objective f X a.xi a.tau

end
end ShiftLimits.Analytic.ModelSpec
