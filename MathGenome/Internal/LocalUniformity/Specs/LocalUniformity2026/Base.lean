import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Int.Interval
import Mathlib.NumberTheory.ArithmeticFunction.Liouville
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.DirichletCharacter.Basic

open scoped BigOperators

namespace LocalUniformity

noncomputable section

/-- Arithmetic sequences are used on positive inputs. The value at zero is auxiliary. -/
abbrev ArithmeticSequence := ℕ → ℂ

/-- Tests and weights on integer samples may also be evaluated at nonpositive integers. -/
abbrev IntegerSequence := ℤ → ℂ

def zeroExtend (f : ArithmeticSequence) : IntegerSequence :=
  fun n => if 0 < n then f n.toNat else 0

def restrictToNat (a : IntegerSequence) : ArithmeticSequence :=
  fun n => a (n : ℤ)

def additivePhase (t : ℝ) : ℂ :=
  Complex.exp ((↑(2 * Real.pi * t) : ℂ) * Complex.I)

def archimedeanTwist (t : ℝ) (n : ℕ) : ℂ :=
  Complex.exp ((t : ℂ) * Complex.I * (Real.log (n : ℝ) : ℂ))

def conjugate (z : ℂ) : ℂ := star z

/-- The paper's `[N]`. -/
def initialSegment (N : ℕ) : Finset ℕ := Finset.Icc 1 N

/-- Independent draws are indexed by a product of their finite sample spaces. -/
def finiteAverage {ι E : Type*} [AddCommMonoid E] [Module ℚ≥0 E]
    (s : Finset ι) (f : ι → E) : E :=
  Finset.expect s f

def weightedAverage {ι E : Type*} [AddCommMonoid E] [SMul ℝ E]
    (s : Finset ι) (weight : ι → ℝ) (f : ι → E) : E :=
  ∑ i ∈ s, weight i • f i

def IsProbabilityWeight {ι : Type*} (s : Finset ι) (weight : ι → ℝ) : Prop :=
  (∀ i ∈ s, 0 ≤ weight i) ∧ ∑ i ∈ s, weight i = 1

/-- An interval with left endpoint `v` and real length `length`. -/
structure ShortInterval where
  v : ℝ
  length : ℝ

namespace ShortInterval

def points (J : ShortInterval) : Set ℝ := Set.Ioc J.v (J.v + J.length)

def integers (J : ShortInterval) : Finset ℤ :=
  Finset.Ioc (Int.floor J.v) (Int.floor (J.v + J.length))

/-- For a positive divisor `d`, this is the interval obtained by dividing both endpoints. -/
def divide (J : ShortInterval) (d : ℝ) : ShortInterval :=
  ⟨J.v / d, J.length / d⟩

/-- The sum is normalized by real length, including when a weight is supplied. -/
def average (J : ShortInterval) (a : IntegerSequence) (D : ℤ → ℝ := fun _ => 1) : ℂ :=
  (∑ n ∈ J.integers, (D n : ℂ) * a n) / (J.length : ℂ)

end ShortInterval

def OneBounded (f : ArithmeticSequence) : Prop :=
  ∀ n : ℕ, 0 < n → ‖f n‖ ≤ 1

def OneBoundedOnIntegers (a : IntegerSequence) : Prop :=
  ∀ n : ℤ, ‖a n‖ ≤ 1

def CoprimeMultiplicative (f : ArithmeticSequence) : Prop :=
  ∀ m n : ℕ, 0 < m → 0 < n → Nat.Coprime m n → f (m * n) = f m * f n

def CompletelyMultiplicative (f : ArithmeticSequence) : Prop :=
  ∀ m n : ℕ, 0 < m → 0 < n → f (m * n) = f m * f n

/-- A bounded weight periodic with a positive integral period, on positive inputs. -/
def BoundedPeriodic (w : ArithmeticSequence) : Prop :=
  (∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 0 < n → ‖w n‖ ≤ C) ∧
    ∃ q : ℕ, 0 < q ∧ ∀ n : ℕ, 0 < n → w (n + q) = w n

/-- The positive-level Dirichlet character acts through reduction modulo its level.
The conductor and primitivity are `DirichletCharacter.conductor` and
`DirichletCharacter.IsPrimitive`. -/
def characterSequence {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    ArithmeticSequence :=
  fun n => χ (n : ZMod q)

def characterTwist {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (t : ℝ) :
    ArithmeticSequence :=
  fun n => characterSequence χ n * archimedeanTwist t n

def primesUpTo (X : ℝ) : Finset ℕ :=
  (Finset.Icc 1 (Nat.floor X)).filter Nat.Prime

def pretentiousDistanceSq (f g : ArithmeticSequence) (X : ℝ) : ℝ :=
  ∑ p ∈ primesUpTo X, (1 - (f p * conjugate (g p)).re) / (p : ℝ)

def pretentiousDistance (f g : ArithmeticSequence) (X : ℝ) : ℝ :=
  Real.sqrt (pretentiousDistanceSq f g X)

def LogAdmissible (X ω : ℝ) : Prop := 2 ≤ ω ∧ ω ≤ X

/-- Positive integers in the logarithmic interval, with both endpoints included. -/
def logWindow (X ω : ℝ) : Finset ℕ :=
  Finset.Icc (max 1 (Nat.ceil (X / ω))) (Nat.floor X)

def logAverage (X ω : ℝ) (u : ArithmeticSequence) : ℂ :=
  (∑ n ∈ logWindow X ω, u n / (n : ℂ)) / (Real.log ω : ℂ)

def liouville (n : ℕ) : ℂ := (ArithmeticFunction.liouville n : ℂ)

def moebius (n : ℕ) : ℂ := (ArithmeticFunction.moebius n : ℂ)

def ShortAdmissible (X H : ℝ) : Prop := 0 < H ∧ H ≤ X

/-- All the moving data, including varying functions, can be encoded by `i`.
For short intervals use `min X H` as the scale, and for logarithmic averages use `ω`. -/
def UniformlyVanishesOn {ι : Type*} (admissible : ι → Prop) (scale error : ι → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ cutoff : ℝ, ∀ i, admissible i → cutoff ≤ scale i → |error i| < ε

namespace BaseSpec

universe u v

def zeroExtendType := ArithmeticSequence → IntegerSequence
def restrictToNatType := IntegerSequence → ArithmeticSequence
def additivePhaseType := ℝ → ℂ
def archimedeanTwistType := ℝ → ArithmeticSequence
def conjugateType := ℂ → ℂ
def initialSegmentType := ℕ → Finset ℕ
def finiteAverageType :=
  ∀ {ι : Type u} {E : Type v} [AddCommMonoid E] [Module ℚ≥0 E], Finset ι → (ι → E) → E
def weightedAverageType :=
  ∀ {ι : Type u} {E : Type v} [AddCommMonoid E] [SMul ℝ E],
    Finset ι → (ι → ℝ) → (ι → E) → E
def isProbabilityWeightType := ∀ {ι : Type u}, Finset ι → (ι → ℝ) → Prop
def pointsType := ShortInterval → Set ℝ
def integersType := ShortInterval → Finset ℤ
def divideType := ShortInterval → ℝ → ShortInterval
def averageType := ShortInterval → IntegerSequence → (ℤ → ℝ) → ℂ
def oneBoundedType := ArithmeticSequence → Prop
def oneBoundedOnIntegersType := IntegerSequence → Prop
def coprimeMultiplicativeType := ArithmeticSequence → Prop
def completelyMultiplicativeType := ArithmeticSequence → Prop
def boundedPeriodicType := ArithmeticSequence → Prop
def characterSequenceType :=
  ∀ {q : ℕ} [NeZero q], DirichletCharacter ℂ q → ArithmeticSequence
def characterTwistType :=
  ∀ {q : ℕ} [NeZero q], DirichletCharacter ℂ q → ℝ → ArithmeticSequence
def primesUpToType := ℝ → Finset ℕ
def pretentiousDistanceSqType := ArithmeticSequence → ArithmeticSequence → ℝ → ℝ
def pretentiousDistanceType := ArithmeticSequence → ArithmeticSequence → ℝ → ℝ
def logAdmissibleType := ℝ → ℝ → Prop
def logWindowType := ℝ → ℝ → Finset ℕ
def logAverageType := ℝ → ℝ → ArithmeticSequence → ℂ
def liouvilleType := ArithmeticSequence
def moebiusType := ArithmeticSequence
def shortAdmissibleType := ℝ → ℝ → Prop
def uniformlyVanishesOnType := ∀ {ι : Type u}, (ι → Prop) → (ι → ℝ) → (ι → ℝ) → Prop

def memIntegersStatement : Prop :=
  ∀ (J : ShortInterval) (n : ℤ), n ∈ J.integers ↔ (n : ℝ) ∈ J.points

def memDivideStatement : Prop :=
  ∀ (J : ShortInterval) (d x : ℝ), 0 < d → (x ∈ (J.divide d).points ↔ x * d ∈ J.points)

def unweightedAverageStatement : Prop :=
  ∀ (J : ShortInterval) (a : IntegerSequence),
    J.average a = (∑ n ∈ J.integers, a n) / (J.length : ℂ)

def restrictZeroExtendStatement : Prop :=
  ∀ (f : ArithmeticSequence) (n : ℕ), 0 < n → restrictToNat (zeroExtend f) n = f n

def memPrimesUpToStatement : Prop :=
  ∀ (X : ℝ) (p : ℕ), p ∈ primesUpTo X ↔ p.Prime ∧ (p : ℝ) ≤ X

def memLogWindowStatement : Prop :=
  ∀ (X ω : ℝ) (n : ℕ), n ∈ logWindow X ω ↔ 0 < n ∧ X / ω ≤ (n : ℝ) ∧ (n : ℝ) ≤ X

def distanceSquareStatement : Prop :=
  ∀ (f g : ArithmeticSequence) (X : ℝ), OneBounded f → OneBounded g →
    pretentiousDistance f g X ^ 2 = pretentiousDistanceSq f g X

def characterZeroStatement : Prop :=
  ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (n : ℕ),
    ¬IsUnit (n : ZMod q) → characterSequence χ n = 0

def modOneStatement : Prop :=
  ∀ (χ : DirichletCharacter ℂ 1) (n : ℕ), characterSequence χ n = 1

def liouvilleParityStatement : Prop :=
  ∀ n : ℕ, 0 < n → liouville n = (-1 : ℂ) ^ ArithmeticFunction.cardFactors n

end BaseSpec

end
end LocalUniformity
