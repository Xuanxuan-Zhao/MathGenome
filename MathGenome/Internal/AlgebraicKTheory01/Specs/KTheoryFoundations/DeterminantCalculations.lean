import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.DeterminantAndSKOne
import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.DeterminantReductionPivots
import Mathlib.Algebra.GroupWithZero.Units.Fintype

/-! The determinant calculation for absolute `K₁` (B06). -/

universe u

namespace KTheoryFoundations.Specs.DeterminantCalculations

open AbsoluteKOne DeterminantAndSKOne ElementaryGroups StableLinear
open DeterminantReductionPivots (HasElementaryDiagonalReduction)

/-- The isomorphism is the determinant and its inverse is the unit diagonal section. -/
def DeterminantEquivalence (R : Type u) [CommRing R] : Prop :=
  ∃ e : KOne R ≃* Rˣ,
    (∀ x : KOne R, e x = det R x) ∧ (∀ a : Rˣ, e.symm a = unitSection R a)

def DiagonalClass : Prop :=
  ∀ {R : Type u} [CommRing R] {n : ℕ} (A : FiniteGL R n) (d : Fin n → Rˣ),
    A.val = Matrix.diagonal (fun i => (d i : R)) →
    of (ofFinite n A) = unitSection R (finiteDet n A)

def FiniteClassOfDiagonalReduction : Prop :=
  ∀ {R : Type u} [CommRing R], HasElementaryDiagonalReduction R →
    ∀ {n : ℕ} (A : FiniteGL R n), of (ofFinite n A) = unitSection R (finiteDet n A)

def DeterminantEquivalenceOfDiagonalReduction : Prop :=
  ∀ {R : Type u} [CommRing R], HasElementaryDiagonalReduction R →
    DeterminantEquivalence R

def ElementaryEqStableSLOfDiagonalReduction : Prop :=
  ∀ {R : Type u} [CommRing R], HasElementaryDiagonalReduction R →
    ElementarySubgroup R = stableSLSubgroup R

def FieldDeterminantEquivalence : Prop :=
  ∀ (F : Type u) [Field F], DeterminantEquivalence F

def EuclideanDeterminantEquivalence : Prop :=
  ∀ (R : Type u) [EuclideanDomain R], DeterminantEquivalence R

def SemilocalDeterminantEquivalence : Prop :=
  ∀ (R : Type u) [CommRing R] [Finite (MaximalSpectrum R)], DeterminantEquivalence R

def FieldElementaryEqStableSL : Prop :=
  ∀ (F : Type u) [Field F], ElementarySubgroup F = stableSLSubgroup F

def EuclideanElementaryEqStableSL : Prop :=
  ∀ (R : Type u) [EuclideanDomain R], ElementarySubgroup R = stableSLSubgroup R

def SemilocalElementaryEqStableSL : Prop :=
  ∀ (R : Type u) [CommRing R] [Finite (MaximalSpectrum R)],
    ElementarySubgroup R = stableSLSubgroup R

/-- The two classes are represented by the one-by-one matrices `1` and `-1`. -/
def IntCalculation : Prop :=
  DeterminantEquivalence ℤ ∧
    (∀ x : KOne ℤ, x = 1 ∨ x = unitSection ℤ (-1)) ∧
    unitSection ℤ (-1) ≠ 1

def FiniteFieldCalculation : Prop :=
  ∀ (F : Type u) [Field F] [Finite F],
    DeterminantEquivalence F ∧ Nat.card (KOne F) = Nat.card F - 1

def TwoElementFieldCalculation : Prop :=
  ∀ (F : Type u) [Field F], Nat.card F = 2 → Subsingleton (KOne F)

end KTheoryFoundations.Specs.DeterminantCalculations
