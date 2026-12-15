import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingRows
import Mathlib.Data.Nat.Sqrt
import Mathlib.Order.Interval.Finset.Nat

open scoped BigOperators

namespace OrdinaryV89

/-- The three test prime families in Part III. -/
inductive TestFamily
  | q
  | r
  | tst
  deriving DecidableEq

namespace CodingTestsSpec

noncomputable section

def dyadicType := ℕ → Prop
def dyadic (n : ℕ) : Prop := ∃ k : ℕ, n = 2 ^ k

def validBaseType := ℕ → Prop
def validBase (B : ℕ) : Prop := dyadic B ∧ 64 ≤ B

def validDilatesType := Finset ℕ → Prop
def validDilates (E : Finset ℕ) : Prop := E.Nonempty ∧ ∀ d ∈ E, 0 < d

def intervalPrimesType := ℕ → Finset Nat.Primes

/-- Rational primes in the half-open interval `(X, 2X]`. -/
def intervalPrimes (X : ℕ) : Finset Nat.Primes :=
  (Finset.Ioc X (2 * X)).subtype Nat.Prime

def testPrimesType := ℕ → ℕ → TestFamily → Finset Nat.Primes

/-- The families 𝒬, ℛ and 𝒯 at scale `P` and fixed base `B`. -/
def testPrimes (B P : ℕ) : TestFamily → Finset Nat.Primes
  | .q => intervalPrimes (B * P)
  | .r => intervalPrimes P
  | .tst => intervalPrimes (16 * P)

def testDilatesType := Finset ℕ → TestFamily → Finset ℕ

/-- A prime `v` in the indicated family contributes the rows of step `d * v`
for the indicated dilates `d`. -/
def testDilates (E : Finset ℕ) : TestFamily → Finset ℕ
  | .q => {1}
  | .r => E
  | .tst => {1}

def uniformAverageType := ∀ (K : Type*) [Field K] (F : Finset Nat.Primes),
  F.Nonempty → (Nat.Primes → K) → K

def uniformAverage (K : Type*) [Field K] (F : Finset Nat.Primes)
    (_ : F.Nonempty) (f : Nat.Primes → K) : K :=
  (1 / (F.card : K)) * ∑ p ∈ F, f p

def starredLengthType := ℕ → ℕ → ℕ

/-- The length `L_* = P ⌊√N⌋`. -/
def starredLength (P N : ℕ) : ℕ := P * N.sqrt

def starredRowAverageType := ∀ (K : Type*) [Field K] (P N s : ℕ)
    [NeZero (starredLength P N)] [NeZero s],
    ProfiniteInt → (Fin (starredLength P N) → K) → K

/-- The progression average `[F]^*_s` with the normalization `s / L_*`. -/
def starredRowAverage (K : Type*) [Field K] (P N s : ℕ)
    [NeZero (starredLength P N)] [NeZero s]
    (z : ProfiniteInt) (F : Fin (starredLength P N) → K) : K :=
  CodingRowsSpec.rowAverage K (starredLength P N) s z F

def starredIntervalAverageType := ∀ (K : Type*) [Field K] (P N : ℕ)
    [NeZero (starredLength P N)], (Fin (starredLength P N) → K) → K

/-- The interval average at length `L_*`. -/
def starredIntervalAverage (K : Type*) [Field K] (P N : ℕ)
    [NeZero (starredLength P N)] (F : Fin (starredLength P N) → K) : K :=
  CodingRowsSpec.intervalAverage K (starredLength P N) F

def memIntervalPrimesStatement : Prop :=
  ∀ (X : ℕ) (p : Nat.Primes), p ∈ intervalPrimes X ↔ X < p.val ∧ p.val ≤ 2 * X

def testPrimesNonemptyStatement : Prop :=
  ∀ (B P : ℕ), 0 < B → 0 < P → ∀ A, (testPrimes B P A).Nonempty

def testPrimesDisjointStatement : Prop :=
  ∀ (B P : ℕ), 64 ≤ B → ∀ (A A' : TestFamily), A ≠ A' →
    Disjoint (testPrimes B P A) (testPrimes B P A')

def testDilatesValidStatement : Prop :=
  ∀ E, validDilates E → ∀ A, validDilates (testDilates E A)

def starredLengthPosStatement : Prop :=
  ∀ (P N : ℕ), 0 < P → 0 < N → 0 < starredLength P N

end

end CodingTestsSpec
end OrdinaryV89
