import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.Core
import Mathlib.Data.Nat.Factorization.Induction

open scoped BigOperators

namespace ArithmeticShiftLaws.PrimePartsSpec

open CoreSpec

/-- The complementary part after deleting the powers at primes of Q. -/
def primeFreePart (Q : Finset ℕ) (n : ℕ) : ℕ :=
  n / primePart Q n

/-- Evaluate the labels of the positive exact prime powers outside Q by multiplication. -/
def primePowerProduct {M : Type*} [CommMonoid M] (Q : Finset ℕ)
    (label : ℕ → ℕ → M) (n : ℕ) : M :=
  ∏ p ∈ n.primeFactors.filter (· ∉ Q), label p (primeExponent p n)

/-- Evaluate the labels of the positive exact prime powers outside Q by addition. -/
def primePowerSum {A : Type*} [AddCommMonoid A] (Q : Finset ℕ)
    (label : ℕ → ℕ → A) (n : ℕ) : A :=
  ∑ p ∈ n.primeFactors.filter (· ∉ Q), label p (primeExponent p n)

def primeParts_specStatement : Prop :=
  ∀ (Q : Finset ℕ) (n : ℕ), IsPrimeSet Q → 0 < n →
    0 < primePart Q n ∧ 0 < primeFreePart Q n ∧
    SupportedOnPrimes (primePart Q n) Q ∧ Avoids (primeFreePart Q n) Q ∧
    (primePart Q n).Coprime (primeFreePart Q n) ∧
    primePart Q n * primeFreePart Q n = n

def primeParts_uniqueStatement : Prop :=
  ∀ (Q : Finset ℕ) (n s v : ℕ), IsPrimeSet Q → 0 < n →
    s * v = n → SupportedOnPrimes s Q → Avoids v Q →
    s = primePart Q n ∧ v = primeFreePart Q n

def primeParts_emptyStatement : Prop :=
  ∀ n : ℕ, primePart ∅ n = 1 ∧ primeFreePart ∅ n = n

def primeParts_mulStatement : Prop :=
  ∀ (Q : Finset ℕ) (m n : ℕ), IsPrimeSet Q → 0 < m → 0 < n →
    primePart Q (m * n) = primePart Q m * primePart Q n ∧
    primeFreePart Q (m * n) = primeFreePart Q m * primeFreePart Q n

def primePowerProduct_specStatement : Prop :=
  ∀ {M : Type*} [CommMonoid M] (Q : Finset ℕ) (label : ℕ → ℕ → M),
    IsMultiplicative (primePowerProduct Q label) ∧
      ∀ p k : ℕ, p.Prime → p ∉ Q → 0 < k → primePowerProduct Q label (p ^ k) = label p k

def primePowerProduct_uniqueStatement : Prop :=
  ∀ {M : Type*} [CommMonoid M] (Q : Finset ℕ) (label : ℕ → ℕ → M) (f : ℕ → M),
    f 1 = 1 →
    (∀ m n : ℕ, 0 < m → 0 < n → Avoids m Q → Avoids n Q →
      m.Coprime n → f (m * n) = f m * f n) →
    (∀ p k : ℕ, p.Prime → p ∉ Q → 0 < k → f (p ^ k) = label p k) →
    ∀ n : ℕ, 0 < n → Avoids n Q → f n = primePowerProduct Q label n

def primePowerSum_specStatement : Prop :=
  ∀ {A : Type*} [AddCommMonoid A] (Q : Finset ℕ) (label : ℕ → ℕ → A),
    primePowerSum Q label 1 = 0 ∧ IsAdditive (primePowerSum Q label) ∧
      ∀ p k : ℕ, p.Prime → p ∉ Q → 0 < k → primePowerSum Q label (p ^ k) = label p k

def primePowerSum_uniqueStatement : Prop :=
  ∀ {A : Type*} [AddCommMonoid A] (Q : Finset ℕ) (label : ℕ → ℕ → A) (f : ℕ → A),
    f 1 = 0 →
    (∀ m n : ℕ, 0 < m → 0 < n → Avoids m Q → Avoids n Q →
      m.Coprime n → f (m * n) = f m + f n) →
    (∀ p k : ℕ, p.Prime → p ∉ Q → 0 < k → f (p ^ k) = label p k) →
    ∀ n : ℕ, 0 < n → Avoids n Q → f n = primePowerSum Q label n

abbrev primeFreePartType := type_of% @primeFreePart
abbrev primePowerProductType := type_of% @primePowerProduct
abbrev primePowerSumType := type_of% @primePowerSum

end ArithmeticShiftLaws.PrimePartsSpec
