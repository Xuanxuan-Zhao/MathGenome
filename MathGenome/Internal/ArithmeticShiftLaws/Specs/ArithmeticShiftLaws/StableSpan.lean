import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.PrimeParts
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

namespace ArithmeticShiftLaws.StableSpanSpec

open CoreSpec

section

variable {A : Type*} [CommRing A] [Algebra ℂ A]

/-- The complex span of the values at positive integers avoiding Q. -/
def primeAvoidingSpan (V : ℕ → A) (Q : Finset ℕ) : Submodule ℂ A :=
  Submodule.span ℂ {x | ∃ n : ℕ, 0 < n ∧ Avoids n Q ∧ V n = x}

/-- A prime set is stable if every finite enlargement gives the same span. -/
def IsStablePrimeSet (V : ℕ → A) (Q : Finset ℕ) : Prop :=
  IsPrimeSet Q ∧ ∀ P : Finset ℕ, IsPrimeSet P → Q ⊆ P →
    primeAvoidingSpan V P = primeAvoidingSpan V Q

/-- Remove all prime powers at primes of P before evaluating V. -/
def primeReducedMap (V : ℕ → A) (P : Finset ℕ) (n : ℕ) : A :=
  V (PrimePartsSpec.primeFreePart P n)

abbrev primeAvoidingSpanType := type_of% @primeAvoidingSpan
abbrev IsStablePrimeSetType := type_of% @IsStablePrimeSet
abbrev primeReducedMapType := type_of% @primeReducedMap

end

def exists_minimal_stablePrimeSetStatement : Prop :=
  ∀ {A : Type*} [CommRing A] [Algebra ℂ A] [FiniteDimensional ℂ A] (V : ℕ → A),
    ∃ Q : Finset ℕ, IsStablePrimeSet V Q ∧
      ∀ P : Finset ℕ, IsPrimeSet P →
        Module.finrank ℂ (primeAvoidingSpan V Q) ≤ Module.finrank ℂ (primeAvoidingSpan V P)

def isStablePrimeSet_monoStatement : Prop :=
  ∀ {A : Type*} [CommRing A] [Algebra ℂ A] (V : ℕ → A) (Q P : Finset ℕ), IsStablePrimeSet V Q → IsPrimeSet P → Q ⊆ P →
    IsStablePrimeSet V P ∧ primeAvoidingSpan V P = primeAvoidingSpan V Q

def exists_stableSubalgebraStatement : Prop :=
  ∀ {A : Type*} [CommRing A] [Algebra ℂ A] (V : ℕ → A) (Q : Finset ℕ), IsMultiplicative V → IsStablePrimeSet V Q →
    ∃ W : Subalgebra ℂ A, W.toSubmodule = primeAvoidingSpan V Q

def primeReducedMap_of_avoidsStatement : Prop :=
  ∀ {A : Type*} (V : ℕ → A) (P : Finset ℕ) (n : ℕ), IsPrimeSet P → 0 < n → Avoids n P →
    primeReducedMap V P n = V n

/-- For P any finite prime enlargement of Q, use the same W to receive the reduced map. -/
def primeReducedMap_liftStatement : Prop :=
  ∀ {A : Type*} [CommRing A] [Algebra ℂ A] (V : ℕ → A) (Q : Finset ℕ), IsMultiplicative V → IsStablePrimeSet V Q →
    ∀ (W : Subalgebra ℂ A), W.toSubmodule = primeAvoidingSpan V Q →
    ∀ (P : Finset ℕ), IsPrimeSet P → Q ⊆ P →
      ∃ G : ℕ → W, IsMultiplicative G ∧
        (∀ n : ℕ, 0 < n → (G n : A) = primeReducedMap V P n) ∧
        (∀ n : ℕ, 0 < n → V n = V (primePart P n) * (G n : A))

end ArithmeticShiftLaws.StableSpanSpec
