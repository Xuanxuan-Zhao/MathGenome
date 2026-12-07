import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.ClassicalAffineSets
import Mathlib.RingTheory.Ideal.MinimalPrime.Basic
import Mathlib.Topology.Irreducible

/-! The vanishing ideal in an affine coordinate ring and its irreducible components. -/

namespace Specs.SchemeFoundations.ClassicalAffineComponents

open ClassicalAffineSets

universe u

variable {k : Type u} [Field k] {n : ℕ} {Z : AlgebraicSet k n}

/-- The ideal of coordinate functions vanishing at every point of `W`. -/
def vanishingIdeal (W : Set Z.Points) : Ideal Z.CoordinateRing where
  carrier := {f | ∀ x ∈ W, AlgebraicSet.eval x f = 0}
  zero_mem' x hx := map_zero _
  add_mem' hf hg x hx := by rw [map_add, hf x hx, hg x hx, add_zero]
  smul_mem' a f hf x hx := by rw [smul_eq_mul, map_mul, hf x hx, mul_zero]

/-- The common zeros in `Z` of an ideal of its coordinate ring. -/
def zeroLocus (J : Ideal Z.CoordinateRing) : Set Z.Points :=
  {x | ∀ f ∈ J, AlgebraicSet.eval x f = 0}

def VanishingIdealType :=
  ∀ {k : Type u} [Field k] {n : ℕ} {Z : AlgebraicSet k n},
    Set Z.Points → Ideal Z.CoordinateRing

def ZeroLocusType :=
  ∀ {k : Type u} [Field k] {n : ℕ} {Z : AlgebraicSet k n},
    Ideal Z.CoordinateRing → Set Z.Points

def IsClosedZeroLocus : Prop :=
  ∀ {k : Type u} [Field k] {n : ℕ} {Z : AlgebraicSet k n} (J : Ideal Z.CoordinateRing),
    IsClosed (zeroLocus J)

def ZeroLocusVanishingIdeal : Prop :=
  ∀ {k : Type u} [Field k] {n : ℕ} {Z : AlgebraicSet k n} {W : Set Z.Points},
    IsClosed W → zeroLocus (vanishingIdeal W) = W

def VanishingIdealZeroLocusEqRadical : Prop :=
  ∀ {k : Type u} [Field k] {n : ℕ} {Z : AlgebraicSet k n} [IsAlgClosed k]
    (J : Ideal Z.CoordinateRing),
    vanishingIdeal (zeroLocus J) = J.radical

/-- A nonempty relatively closed subset is irreducible exactly when its ideal is prime. -/
def IsIrreducibleIffVanishingIdealIsPrime : Prop :=
  ∀ {k : Type u} [Field k] {n : ℕ} {Z : AlgebraicSet k n} [IsAlgClosed k]
    {W : Set Z.Points}, IsClosed W → W.Nonempty →
      (IsIrreducible W ↔ (vanishingIdeal W).IsPrime)

/-- The vanishing ideal gives the component bijection with minimal primes of `k[Z]`. -/
def IrreducibleComponentsCorrespondence : Prop :=
  ∀ {k : Type u} [Field k] {n : ℕ} [IsAlgClosed k] (Z : AlgebraicSet k n),
    Set.BijOn vanishingIdeal (irreducibleComponents Z.Points) (minimalPrimes Z.CoordinateRing)

def FiniteIrreducibleComponents : Prop :=
  ∀ {k : Type u} [Field k] {n : ℕ} [IsAlgClosed k] (Z : AlgebraicSet k n),
    (irreducibleComponents Z.Points).Finite

def IrreducibleComponentsEqEmpty : Prop :=
  ∀ {k : Type u} [Field k] {n : ℕ} (Z : AlgebraicSet k n),
    Z.carrier = ∅ → irreducibleComponents Z.Points = ∅

end Specs.SchemeFoundations.ClassicalAffineComponents
