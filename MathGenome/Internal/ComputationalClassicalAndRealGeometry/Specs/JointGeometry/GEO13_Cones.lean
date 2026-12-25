import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Algebra.Order.Ring.Ordering.Defs
import Mathlib.Data.Fintype.Powerset

/-! The shared algebraic definitions from GEO-13, Chapters 1–3. -/

namespace Specs.JointGeometry.GEO13

open scoped BigOperators

section Ring

variable {A : Type*} [CommRing A]

def IsPreorderingType := ∀ {A : Type*} [CommRing A], Set A → Prop

/-- A preordering contains the squares and is closed under addition and multiplication. -/
def IsPreordering (P : Set A) : Prop :=
  (∀ a : A, a ^ 2 ∈ P) ∧
  (∀ ⦃a b : A⦄, a ∈ P → b ∈ P → a + b ∈ P) ∧
  (∀ ⦃a b : A⦄, a ∈ P → b ∈ P → a * b ∈ P)

def IsProperPreorderingType := ∀ {A : Type*} [CommRing A], Set A → Prop

/-- Properness excludes the negative of the multiplicative identity. -/
def IsProperPreordering (P : Set A) : Prop :=
  IsPreordering P ∧ -1 ∉ P

def coneSupportType := ∀ {A : Type*} [CommRing A], Set A → Set A

/-- The set of elements whose two signs both belong to the cone. -/
def coneSupport (P : Set A) : Set A :=
  {a | a ∈ P ∧ -a ∈ P}

def IsPrimeConeType := ∀ {A : Type*} [CommRing A], Set A → Prop

/-- A prime cone is a total proper preordering whose support is a prime ideal. -/
def IsPrimeCone (P : Set A) : Prop :=
  IsProperPreordering P ∧
  (∀ a : A, a ∈ P ∨ -a ∈ P) ∧
  ∃ I : Ideal A, I.IsPrime ∧ (I : Set A) = coneSupport P

def sumOfSquaresType := ∀ (A : Type*) [CommRing A], Set A

/-- Finite sums of squares, with the empty sum allowed. -/
def sumOfSquares (A : Type*) [CommRing A] : Set A :=
  {a | ∃ m : ℕ, ∃ q : Fin m → A, a = ∑ j, q j ^ 2}

def generatedPreorderingType := ∀ {A : Type*} [CommRing A] {k : ℕ}, (Fin k → A) → Set A

/-- The squarefree products are indexed by the subsets of the generator indices. -/
def generatedPreordering {k : ℕ} (g : Fin k → A) : Set A :=
  {a | ∃ σ : Finset (Fin k) → A, (∀ s, σ s ∈ sumOfSquares A) ∧
    a = ∑ s : Finset (Fin k), σ s * (∏ i ∈ s, g i)}

def generatedQuadraticModuleType :=
  ∀ {A : Type*} [CommRing A] {k : ℕ}, (Fin k → A) → Set A

/-- One free sum of squares and one sum-of-squares multiplier per generator. -/
def generatedQuadraticModule {k : ℕ} (g : Fin k → A) : Set A :=
  {a | ∃ σ₀ ∈ sumOfSquares A, ∃ σ : Fin k → A, (∀ i, σ i ∈ sumOfSquares A) ∧
    a = σ₀ + ∑ i, σ i * g i}

def IsQuadraticModuleType := ∀ {A : Type*} [CommRing A], Set A → Prop

/-- Quadratic modules contain one and admit addition and scaling by squares. -/
def IsQuadraticModule (M : Set A) : Prop :=
  1 ∈ M ∧
  (∀ ⦃a b : A⦄, a ∈ M → b ∈ M → a + b ∈ M) ∧
  (∀ (p : A) ⦃a : A⦄, a ∈ M → p ^ 2 * a ∈ M)

def properPreordering_iff_exists_ringPreordering : Prop :=
  ∀ {A : Type*} [CommRing A] (P : Set A),
    IsProperPreordering P ↔ ∃ T : RingPreordering A, (T : Set A) = P

def primeCone_iff_exists_ringOrdering : Prop :=
  ∀ {A : Type*} [CommRing A] (P : Set A),
    IsPrimeCone P ↔ ∃ T : RingPreordering A, T.IsOrdering ∧ (T : Set A) = P

end Ring

def basicClosedSetType :=
  ∀ {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] {n k : ℕ},
    (Fin k → MvPolynomial (Fin n) R) → Set (Fin n → R)

/-- The points at which every generator has nonnegative value. -/
def basicClosedSet {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    {n k : ℕ} (g : Fin k → MvPolynomial (Fin n) R) : Set (Fin n → R) :=
  {a | ∀ i, 0 ≤ MvPolynomial.eval a (g i)}

end Specs.JointGeometry.GEO13
