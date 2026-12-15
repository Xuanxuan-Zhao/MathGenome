import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Base

open scoped BigOperators

namespace OrdinaryV89

noncomputable section

/-! Arithmetic conventions of v89, Section 1. -/

/-- The value at zero is auxiliary. Arithmetic hypotheses concern positive inputs. -/
abbrev ArithmeticSequence := LocalUniformity.ArithmeticSequence
abbrev IntegerSequence := LocalUniformity.IntegerSequence
abbrev zeroExtend := LocalUniformity.zeroExtend
abbrev OneBounded := LocalUniformity.OneBounded
abbrev BoundedPeriodic := LocalUniformity.BoundedPeriodic
abbrev liouville := LocalUniformity.liouville
abbrev moebius := LocalUniformity.moebius

/-- The paper includes the normalization at one in multiplicativity. -/
def Multiplicative (b : ArithmeticSequence) : Prop :=
  b 1 = 1 ∧ LocalUniformity.CoprimeMultiplicative b

/-- Complete multiplicativity drops the coprimality condition. -/
def CompletelyMultiplicative (b : ArithmeticSequence) : Prop :=
  b 1 = 1 ∧ LocalUniformity.CompletelyMultiplicative b

/-- The separate zero case makes no demand on the auxiliary value at zero. -/
def ZeroOnPositive (b : ArithmeticSequence) : Prop :=
  ∀ n : ℕ, 0 < n → b n = 0

abbrev log := Real.log

/-- The paper's `[m]` is the set of indices from zero through `m - 1`. -/
abbrev BlockIndex (m : ℕ) := Fin m

/-- The positive integer prefix with real cutoff `X`. -/
def prefixIndices (X : ℝ) : Finset ℕ :=
  LocalUniformity.initialSegment (Nat.floor X)

/-- The denominator is the real cutoff, independently of the integer count. -/
def prefixAverage (X : ℝ) (b : ArithmeticSequence) : ℂ :=
  (∑ n ∈ prefixIndices X, b n) / (X : ℂ)

/-- The closed unit disk used for the prediction variables. -/
def K : Set ℂ := {z | ‖z‖ ≤ 1}

namespace ArithDefsSpec

def arithmeticSequenceType := Type
def integerSequenceType := Type
def zeroExtendType := ArithmeticSequence → IntegerSequence
def oneBoundedType := ArithmeticSequence → Prop
def boundedPeriodicType := ArithmeticSequence → Prop
def liouvilleType := ArithmeticSequence
def moebiusType := ArithmeticSequence
def multiplicativeType := ArithmeticSequence → Prop
def completelyMultiplicativeType := ArithmeticSequence → Prop
def zeroOnPositiveType := ArithmeticSequence → Prop
def logType := ℝ → ℝ
def blockIndexType := ℕ → Type
def prefixIndicesType := ℝ → Finset ℕ
def prefixAverageType := ℝ → ArithmeticSequence → ℂ
def kType := Set ℂ

def zeroExtendNonpositiveStatement : Prop :=
  ∀ (b : ArithmeticSequence) (n : ℤ), n ≤ 0 → zeroExtend b n = 0

def zeroExtendPositiveStatement : Prop :=
  ∀ (b : ArithmeticSequence) (n : ℤ), 0 < n → zeroExtend b n = b n.toNat

def memPrefixIndicesStatement : Prop :=
  ∀ (X : ℝ) (n : ℕ), n ∈ prefixIndices X ↔ 0 < n ∧ (n : ℝ) ≤ X

def zeroExtendMemKStatement : Prop :=
  ∀ (b : ArithmeticSequence), OneBounded b → ∀ n : ℤ, zeroExtend b n ∈ K

def multiplicativeDichotomyStatement : Prop :=
  ∀ (b : ArithmeticSequence), LocalUniformity.CoprimeMultiplicative b ↔
    Multiplicative b ∨ ZeroOnPositive b

def zeroExtendOfZeroOnPositiveStatement : Prop :=
  ∀ (b : ArithmeticSequence), ZeroOnPositive b → ∀ n : ℤ, zeroExtend b n = 0

def prefixAverageOfZeroOnPositiveStatement : Prop :=
  ∀ (b : ArithmeticSequence), ZeroOnPositive b → ∀ X : ℝ, prefixAverage X b = 0

def liouvilleCompletelyMultiplicativeStatement : Prop :=
  CompletelyMultiplicative liouville

def moebiusMultiplicativeStatement : Prop :=
  Multiplicative moebius

def moebiusPiecewiseStatement : Prop :=
  ∀ n : ℕ, 0 < n → moebius n = if Squarefree n then liouville n else 0

end ArithDefsSpec

end
end OrdinaryV89
