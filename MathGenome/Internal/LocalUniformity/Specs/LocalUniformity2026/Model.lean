import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.ModelData
import Mathlib.Data.PNat.Defs
import Mathlib.Analysis.Real.Sqrt

namespace LocalUniformity

/-- A primitive character, indexed by its positive conductor. -/
structure ModelCharacter where
  level : ℕ+
  character : DirichletCharacter ℂ (level : ℕ)
  primitive : character.IsPrimitive

/-- A primitive character together with a real frequency. -/
structure ModelPair where
  xi : ModelCharacter
  tau : ℝ

namespace ModelSpec

noncomputable section

/-- Arithmetic sequences are tested on the positive integers. -/
def ZeroOnPositive (f : ArithmeticSequence) : Prop :=
  ∀ n : ℕ, 0 < n → f n = 0

/-- A fixed threshold on the paper's large-`X` range. -/
def LargeScale (X : ℝ) : Prop := Real.exp 1 ≤ X

def zeroPair : ModelPair :=
  ⟨⟨1, 1, DirichletCharacter.isPrimitive_one_level_one⟩, 0⟩

def objective (f : ArithmeticSequence) (X : ℝ) (ξ : ModelCharacter) (v : ℝ) : ℝ :=
  ‖roughDirichletSeries (modelCutoff X) (completeExtension f) ξ.character
    ((1 + (1 / modelUpperLog X : ℝ) : ℝ) + (v : ℂ) * Complex.I)‖

def AdmissiblePair (X : ℝ) (a : ModelPair) : Prop :=
  (a.xi.character.conductor : ℝ) ≤ Real.sqrt (modelCutoff X) ∧
    |a.tau| ≤ modelHeight X

def IsMaximizer (f : ArithmeticSequence) (X : ℝ) (a : ModelPair) : Prop :=
  AdmissiblePair X a ∧
    ∀ b : ModelPair, AdmissiblePair X b →
      objective f X b.xi b.tau ≤ objective f X a.xi a.tau

/-- Any maximizer is allowed for nonzero input; zero input has a fixed pair. -/
def IsChoice (f : ArithmeticSequence) (X : ℝ) (a : ModelPair) : Prop :=
  (ZeroOnPositive f → a = zeroPair) ∧ (¬ ZeroOnPositive f → IsMaximizer f X a)

open Classical in
def coefficient (f : ArithmeticSequence) (X : ℝ) (a : ModelPair) : ℂ :=
  if ¬ ZeroOnPositive f ∧ |a.tau| ≤ modelHeight X / 2 then
    (∑ n ∈ (initialSegment (Nat.floor (modelUpper X))).filter
        (fun n ↦ n ∈ roughNumbers (modelCutoff X)),
      completeExtension f n * conjugate (characterSequence a.xi.character n) *
        archimedeanTwist (-a.tau) n) /
      ((modelUpper X * roughDensity (modelCutoff X) : ℝ) : ℂ)
  else 0

open Classical in
def model (f : ArithmeticSequence) (X : ℝ) (a : ModelPair) : ArithmeticSequence :=
  if ZeroOnPositive f then 1 else modelSequence (modelCutoff X) f a.xi.character a.tau

open Classical in
def complete (f : ArithmeticSequence) (X : ℝ) (a : ModelPair) : ArithmeticSequence :=
  if ZeroOnPositive f then 1 else completeModel (modelCutoff X) f a.xi.character a.tau

def remainder (f : ArithmeticSequence) (X : ℝ) (a : ModelPair) : ArithmeticSequence :=
  fun n ↦ f n - coefficient f X a * model f X a n

def zeroPairType := ModelPair
def objectiveType := ArithmeticSequence → ℝ → ModelCharacter → ℝ → ℝ
def admissiblePairType := ℝ → ModelPair → Prop
def choicePredicateType := ArithmeticSequence → ℝ → ModelPair → Prop
def coefficientType := ArithmeticSequence → ℝ → ModelPair → ℂ
def sequenceType := ArithmeticSequence → ℝ → ModelPair → ArithmeticSequence

def maximizerExistsStatement : Prop :=
  ∀ (f : ArithmeticSequence) (X : ℝ), OneBounded f → CoprimeMultiplicative f →
    LargeScale X → ¬ ZeroOnPositive f → ∃ a, IsMaximizer f X a

def choiceExistsStatement : Prop :=
  ∀ (f : ArithmeticSequence) (X : ℝ), OneBounded f → CoprimeMultiplicative f →
    LargeScale X → ∃ a, IsChoice f X a

/-- A tie-breaking rule works simultaneously for all inputs using only `f` and `X`. -/
def choiceRuleStatement : Prop :=
  ∃ select : ArithmeticSequence → ℝ → ModelPair,
    ∀ (f : ArithmeticSequence) (X : ℝ), OneBounded f → CoprimeMultiplicative f →
      LargeScale X → IsChoice f X (select f X)

def zeroModelStatement : Prop :=
  ∀ (f : ArithmeticSequence) (X : ℝ) (a : ModelPair),
    ZeroOnPositive f → IsChoice f X a →
    a = zeroPair ∧ coefficient f X a = 0 ∧ model f X a = 1 ∧ complete f X a = 1 ∧
      ZeroOnPositive (remainder f X a)

end

end ModelSpec
end LocalUniformity
