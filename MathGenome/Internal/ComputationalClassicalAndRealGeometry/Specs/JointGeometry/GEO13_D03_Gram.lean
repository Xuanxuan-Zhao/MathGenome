import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.FieldTheory.IsRealClosed.Basic
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_MonomialCount
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_D03_Weighted

namespace JointGeometry.BoundedGram

open MvPolynomial MonomialCount

noncomputable section

/-- Indices of the monomials in (n) variables of total degree at most (B). -/
abbrev Index (n B : ℕ) := ↥(exponentsUpTo n B)

/-- The finitely supported exponent of a bounded monomial. -/
def exponent {n B : ℕ} (i : Index n B) : Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm i.val

/-- The monomial of the indicated index with coefficient one. -/
def basisMonomial (A : Type*) [CommSemiring A] {n B : ℕ} (i : Index n B) :
    MvPolynomial (Fin n) A :=
  monomial (exponent i) 1

/-- Assemble a polynomial from its bounded coefficient list. -/
def ofCoefficients {A : Type*} [CommSemiring A] {n B : ℕ} (c : Index n B → A) :
    MvPolynomial (Fin n) A :=
  ∑ i, monomial (exponent i) (c i)

/-- The sum of the outer products of the coefficient vectors. -/
def gramMatrix {A : Type*} [CommSemiring A] {n B m : ℕ}
    (z : Fin m → Index n B → A) : Matrix (Index n B) (Index n B) A :=
  fun i j => ∑ k, z k i * z k j

/-- The polynomial obtained by applying the matrix to the monomial column. -/
def gramPolynomial {A : Type*} [CommRing A] {n B : ℕ}
    (Q : Matrix (Index n B) (Index n B) A) : MvPolynomial (Fin n) A :=
  WeightedPSD.quadratic (Q.map (C : A →+* MvPolynomial (Fin n) A)) (basisMonomial A)

end

end JointGeometry.BoundedGram

namespace Specs.JointGeometry.BoundedGram

open _root_.JointGeometry.BoundedGram
open MvPolynomial

universe u v

def CoefficientDegree : Prop :=
  ∀ {A : Type u} [CommSemiring A] {n B : ℕ} (c : Index n B → A),
    (ofCoefficients c).totalDegree ≤ B

def CoefficientExpansion : Prop :=
  ∀ {A : Type u} [CommSemiring A] {n B : ℕ} (p : MvPolynomial (Fin n) A),
    p.totalDegree ≤ B →
      ofCoefficients (fun i : Index n B => p.coeff (exponent i)) = p

def GramIdentity : Prop :=
  ∀ {A : Type u} [CommRing A] {n B m : ℕ} (z : Fin m → Index n B → A),
    gramPolynomial (gramMatrix z) = ∑ k, ofCoefficients (z k) ^ 2

def GramSpecialization : Prop :=
  ∀ {A : Type u} {S : Type v} [CommRing A] [CommRing S] (f : A →+* S)
    {n B m : ℕ} (z : Fin m → Index n B → A),
    let z' : Fin m → Index n B → S := fun k i => f (z k i)
    (gramMatrix z).map f = gramMatrix z' ∧
      (∀ k, map f (ofCoefficients (z k)) = ofCoefficients (z' k)) ∧
      map f (gramPolynomial (gramMatrix z)) =
        gramPolynomial (gramMatrix z') ∧
      gramPolynomial (gramMatrix z') = ∑ k, ofCoefficients (z' k) ^ 2

/-- A list of length at most the monomial count, padded by zero where needed. -/
def CompressSquares : Prop :=
  ∀ {R : Type u} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]
    {n B m : ℕ} (p : Fin m → MvPolynomial (Fin n) R),
    (∀ k, (p k).totalDegree ≤ B) →
      ∃ q : Fin (Nat.choose (n + B) n) → MvPolynomial (Fin n) R,
        (∀ k, (q k).totalDegree ≤ B) ∧ (∑ k, p k ^ 2) = ∑ k, q k ^ 2

end Specs.JointGeometry.BoundedGram
