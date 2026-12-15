import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ArithDefs
import Mathlib.Analysis.SpecialFunctions.Exp

open Filter
open scoped BigOperators Topology

namespace OrdinaryV89

noncomputable section

/-- Evaluate a positive-level Dirichlet character on the residue class of an integer prefix index. -/
abbrev characterSequence {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    ArithmeticSequence :=
  LocalUniformity.characterSequence χ

/-- The twist by the positive phase `n ^ (it)`. -/
abbrev characterTwist {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (t : ℝ) :
    ArithmeticSequence :=
  LocalUniformity.characterTwist χ t

abbrev pretentiousDistanceSq := LocalUniformity.pretentiousDistanceSq

/-- The real frequencies with absolute value at most `X ^ A`. -/
def frequencyBox (A X : ℝ) : Set ℝ :=
  Set.Icc (-(X ^ A)) (X ^ A)

/-- The least squared distance in the frequency box. -/
def minimumDistanceSq {q : ℕ} [NeZero q] (b : ArithmeticSequence)
    (χ : DirichletCharacter ℂ q) (A X : ℝ) : ℝ :=
  sInf ((fun t => pretentiousDistanceSq b (characterTwist χ t) X) '' frequencyBox A X)

/-- The prefix average with the conjugate of the character twist as weight. -/
def twistedPrefixAverage {q : ℕ} [NeZero q] (b : ArithmeticSequence)
    (χ : DirichletCharacter ℂ q) (v X : ℝ) : ℂ :=
  prefixAverage X (fun n => b n * star (characterTwist χ v n))

/-- The greatest modulus of a twisted prefix average in the frequency box. -/
def maximumTwistedPrefixNorm {q : ℕ} [NeZero q] (b : ArithmeticSequence)
    (χ : DirichletCharacter ℂ q) (A X : ℝ) : ℝ :=
  sSup ((fun v => ‖twistedPrefixAverage b χ v X‖) '' frequencyBox A X)

/-- The squared distance tends to infinity at height `X ^ A` for every fixed character. -/
def DAtHeight (A : ℝ) (b : ArithmeticSequence) : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
    Tendsto (minimumDistanceSq b χ A) atTop atTop

/-- Strong aperiodicity, condition (D). -/
def D (b : ArithmeticSequence) : Prop := DAtHeight 1 b

/-- Uniform cancellation of twisted prefix averages, condition (T). -/
def T (b : ArithmeticSequence) : Prop :=
  ∀ (A : ℝ), 1 ≤ A → ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
    Tendsto (maximumTwistedPrefixNorm b χ A) atTop (𝓝 0)

namespace CharacterDefsSpec

def characterSequenceType :=
  ∀ {q : ℕ} [NeZero q], DirichletCharacter ℂ q → ArithmeticSequence

def characterTwistType :=
  ∀ {q : ℕ} [NeZero q], DirichletCharacter ℂ q → ℝ → ArithmeticSequence

def pretentiousDistanceSqType := ArithmeticSequence → ArithmeticSequence → ℝ → ℝ
def frequencyBoxType := ℝ → ℝ → Set ℝ

def minimumDistanceSqType :=
  ∀ {q : ℕ} [NeZero q], ArithmeticSequence → DirichletCharacter ℂ q → ℝ → ℝ → ℝ

def twistedPrefixAverageType :=
  ∀ {q : ℕ} [NeZero q], ArithmeticSequence → DirichletCharacter ℂ q → ℝ → ℝ → ℂ

def maximumTwistedPrefixNormType := minimumDistanceSqType
def dAtHeightType := ℝ → ArithmeticSequence → Prop
def dType := ArithmeticSequence → Prop
def tType := ArithmeticSequence → Prop

def characterSequenceEqZeroStatement : Prop :=
  ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (n : ℕ),
    ¬IsUnit (n : ZMod q) → characterSequence χ n = 0

def characterSequenceNormOfIsUnitStatement : Prop :=
  ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (n : ℕ),
    IsUnit (n : ZMod q) → ‖characterSequence χ n‖ = 1

def characterSequenceModOneStatement : Prop :=
  ∀ (χ : DirichletCharacter ℂ 1) (n : ℕ), characterSequence χ n = 1

def conjugateCharacterTwistStatement : Prop :=
  ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (t : ℝ) (n : ℕ),
    star (characterTwist χ t n) =
      star (characterSequence χ n) * LocalUniformity.archimedeanTwist (-t) n

def pretentiousDistanceSqTwistStatement : Prop :=
  ∀ {q : ℕ} [NeZero q] (b : ArithmeticSequence) (χ : DirichletCharacter ℂ q)
    (t X : ℝ),
    pretentiousDistanceSq b (characterTwist χ t) X =
      ∑ p ∈ LocalUniformity.primesUpTo X,
        (1 - (b p * star (characterSequence χ p) *
          LocalUniformity.archimedeanTwist (-t) p).re) / (p : ℝ)

def twistedPrefixNormStatement : Prop :=
  ∀ {q : ℕ} [NeZero q] (b : ArithmeticSequence) (χ : DirichletCharacter ℂ q)
    (v X : ℝ), 0 < X →
    ‖twistedPrefixAverage b χ v X‖ =
      (1 / X) * ‖∑ n ∈ prefixIndices X,
        b n * star (characterSequence χ n) * LocalUniformity.archimedeanTwist (-v) n‖

def memFrequencyBoxStatement : Prop :=
  ∀ (A X t : ℝ), t ∈ frequencyBox A X ↔ |t| ≤ X ^ A

def minimumDistanceSqAttainedStatement : Prop :=
  ∀ {q : ℕ} [NeZero q] (b : ArithmeticSequence) (χ : DirichletCharacter ℂ q)
    (A X : ℝ), 0 ≤ X →
    IsLeast ((fun t => pretentiousDistanceSq b (characterTwist χ t) X) '' frequencyBox A X)
      (minimumDistanceSq b χ A X)

def maximumTwistedPrefixNormAttainedStatement : Prop :=
  ∀ {q : ℕ} [NeZero q] (b : ArithmeticSequence) (χ : DirichletCharacter ℂ q)
    (A X : ℝ), 0 ≤ X →
    IsGreatest ((fun v => ‖twistedPrefixAverage b χ v X‖) '' frequencyBox A X)
      (maximumTwistedPrefixNorm b χ A X)

def dAtHeightIffUniformStatement : Prop :=
  ∀ (A : ℝ) (b : ArithmeticSequence), DAtHeight A b ↔
    ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (M : ℝ),
      ∀ᶠ X in atTop, ∀ t : ℝ, |t| ≤ X ^ A →
        M ≤ pretentiousDistanceSq b (characterTwist χ t) X

def tIffUniformStatement : Prop :=
  ∀ b : ArithmeticSequence, T b ↔
    ∀ (A : ℝ), 1 ≤ A → ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (ε : ℝ),
      0 < ε → ∀ᶠ X in atTop, ∀ v : ℝ, |v| ≤ X ^ A →
        ‖twistedPrefixAverage b χ v X‖ < ε

end CharacterDefsSpec

end
end OrdinaryV89
