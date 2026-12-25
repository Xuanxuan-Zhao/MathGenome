import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Data.Fintype.BigOperators

/-! The commutative-ring part of GEO13-C02-05. -/

namespace Specs.JointGeometry.GEO13

open scoped BigOperators

variable {A : Type*} [CommRing A]

def IsRealIdealType := ∀ {A : Type*} [CommRing A], Ideal A → Prop

/-- Every summand's base belongs to a real ideal containing a finite sum of squares. -/
def IsRealIdeal (J : Ideal A) : Prop :=
  ∀ (n : ℕ) (a : Fin n → A), (∑ j, a j ^ 2) ∈ J → ∀ j, a j ∈ J

def realRadicalType := ∀ {A : Type*} [CommRing A], Ideal A → Set A

/-- Membership in the real radical is witnessed by a positive exponent and a finite
sum of squares, allowing the empty sum. -/
def realRadical (I : Ideal A) : Set A :=
  {f | ∃ m : ℕ, 1 ≤ m ∧ ∃ (n : ℕ) (a : Fin n → A),
    f ^ (2 * m) + ∑ j, a j ^ 2 ∈ I}

def realRadicalIdealType := ∀ {A : Type*} [CommRing A], Ideal A → Ideal A

/-- The intersection over the prime ideals above `I` with orderable residue fields. -/
def realRadicalIdeal (I : Ideal A) : Ideal A :=
  sInf {p | I ≤ p ∧ p.IsPrime ∧
    ∃ o : LinearOrder (FractionRing (A ⧸ p)),
      letI := o
      IsStrictOrderedRing (FractionRing (A ⧸ p))}

def realRadical_eq_prime_intersection : Prop :=
  ∀ {A : Type*} [CommRing A] (I : Ideal A),
    realRadical I = (realRadicalIdeal I : Set A)

def IsRealIdeal.isRadical : Prop :=
  ∀ {A : Type*} [CommRing A] (J : Ideal A), IsRealIdeal J → J.IsRadical

def realRadical_isLeast : Prop :=
  ∀ {A : Type*} [CommRing A] (I : Ideal A),
    IsLeast {J : Ideal A | I ≤ J ∧ IsRealIdeal J} (realRadicalIdeal I)

end Specs.JointGeometry.GEO13
