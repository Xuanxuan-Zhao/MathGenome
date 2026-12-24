import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.Homogeneous
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Algebra.Polynomial.Derivative

noncomputable section

namespace YeChenII.ClResultantSpec

open RatdefsSpec HomogeneousSpec

abbrev SylvesterIndex (n : ℕ) := Fin (n + 1) ⊕ Fin (n + 1)

/-- Monomial indices of the output, in increasing order. -/
def rowDegree {n : ℕ} (i : SylvesterIndex n) : Fin ((n + 1) + (n + 1)) :=
  finSumFinEquiv i

/-- Column (left, j) is the coefficient vector of the j-th monomial times A.
The right columns use B. The forms have degree n+1 and the multipliers degree n. -/
def sylvesterMatrix {R : Type*} [CommRing R] {n : ℕ}
    (A B : Fin (n + 2) → R) : Matrix (SylvesterIndex n) (SylvesterIndex n) R :=
  fun i j => Sum.elim
    (fun k : Fin (n + 1) =>
      if h : (k : ℕ) ≤ rowDegree i ∧ (rowDegree i : ℕ) - k < n + 2 then
        A ⟨rowDegree i - k, h.2⟩ else 0)
    (fun k : Fin (n + 1) =>
      if h : (k : ℕ) ≤ rowDegree i ∧ (rowDegree i : ℕ) - k < n + 2 then
        B ⟨rowDegree i - k, h.2⟩ else 0) j

def binaryResultant {n : ℕ} (A B : BinaryForm (n + 1)) : ℂ :=
  (sylvesterMatrix A B).det

/-- Coefficient vectors of the two homogeneous partial derivatives. -/
def partialX {R : Type*} [CommRing R] {m : ℕ}
    (P : Fin (m + 2) → R) : Fin (m + 1) → R :=
  fun i => ((i : ℕ) + 1 : ℕ) * P i.succ

def partialY {R : Type*} [CommRing R] {m : ℕ}
    (P : Fin (m + 2) → R) : Fin (m + 1) → R :=
  fun i => (m + 1 - (i : ℕ) : ℕ) * P i.castSucc

def binaryDiscriminant {n : ℕ} (P : BinaryForm (n + 2)) : ℂ :=
  binaryResultant (partialX P : BinaryForm (n + 1)) (partialY P)

/-- A double zero in the finite chart, or vanishing of the constant and linear
coefficients of the local polynomial P(1,w) at infinity. -/
def HasMultipleProjectiveRoot {n : ℕ} (P : BinaryForm (n + 2)) : Prop :=
  (∃ z : ℂ, (dehomogenize P).eval z = 0 ∧ (dehomogenize P).derivative.eval z = 0) ∨
    P (Fin.last (n + 2)) = 0 ∧ P (Fin.last (n + 1)).castSucc = 0

def sylvesterMatrix_mulVec_type : Prop :=
  ∀ {n : ℕ} (A B : BinaryForm (n + 1)) (u : SylvesterIndex n → ℂ)
      (i : SylvesterIndex n),
    (sylvesterMatrix A B).mulVec u i =
      (dehomogenize (fun k : Fin (n + 1) => u (.inl k)) * dehomogenize A +
       dehomogenize (fun k : Fin (n + 1) => u (.inr k)) * dehomogenize B).coeff
       (rowDegree i)

def binaryResultant_eq_zero_iff_type : Prop :=
  ∀ {n : ℕ} (A B : BinaryForm (n + 1)), binaryResultant A B = 0 ↔
    ∃ X Y : ℂ, (X, Y) ≠ 0 ∧ evalBinaryForm A X Y = 0 ∧ evalBinaryForm B X Y = 0

def binaryResultant_ne_zero_iff_exactDegree_type : Prop :=
  ∀ {n : ℕ} (A B : BinaryForm (n + 1)), binaryResultant A B ≠ 0 ↔
    dehomogenize B ≠ 0 ∧ IsCoprime (dehomogenize A) (dehomogenize B) ∧
      max (dehomogenize A).natDegree (dehomogenize B).natDegree = n + 1

def binaryDiscriminant_eq_zero_iff_type : Prop :=
  ∀ {n : ℕ} (P : BinaryForm (n + 2)), P ≠ 0 →
    (binaryDiscriminant P = 0 ↔ HasMultipleProjectiveRoot P)

def binaryResultant_polynomial_type : Prop :=
  ∀ n : ℕ, ∃ F : MvPolynomial (Fin (n + 2) ⊕ Fin (n + 2)) ℂ,
    F.IsHomogeneous ((n + 1) + (n + 1)) ∧
    ∀ A B : BinaryForm (n + 1),
      MvPolynomial.eval (Sum.elim A B) F = binaryResultant A B

def binaryDiscriminant_polynomial_type : Prop :=
  ∀ n : ℕ, ∃ F : MvPolynomial (Fin (n + 3)) ℂ,
    F.IsHomogeneous ((n + 1) + (n + 1)) ∧
    ∀ P : BinaryForm (n + 2), MvPolynomial.eval P F = binaryDiscriminant P

def binaryResultant_scale_type : Prop :=
  ∀ {n : ℕ} (A B : BinaryForm (n + 1)) (a b : ℂ),
    binaryResultant (a • A) (b • B) = a ^ (n + 1) * b ^ (n + 1) * binaryResultant A B

def binaryDiscriminant_scale_type : Prop :=
  ∀ {n : ℕ} (P : BinaryForm (n + 2)) (c : ℂ),
    binaryDiscriminant (c • P) = c ^ ((n + 1) + (n + 1)) * binaryDiscriminant P

universe u

abbrev sylvesterMatrix_type := {R : Type u} → [CommRing R] → {n : ℕ} →
  (Fin (n + 2) → R) → (Fin (n + 2) → R) → Matrix (SylvesterIndex n) (SylvesterIndex n) R
abbrev partialX_type := {R : Type u} → [CommRing R] → {m : ℕ} →
  (Fin (m + 2) → R) → Fin (m + 1) → R
abbrev partialY_type := partialX_type.{u}
abbrev binaryResultant_type := {n : ℕ} → BinaryForm (n + 1) → BinaryForm (n + 1) → ℂ
abbrev binaryDiscriminant_type := {n : ℕ} → BinaryForm (n + 2) → ℂ
abbrev HasMultipleProjectiveRoot_type := {n : ℕ} → BinaryForm (n + 2) → Prop

def binaryResultant_ne_zero_iff_admissible_type : Prop :=
  ∀ {n : ℕ} (A B : BinaryForm (n + 1)), binaryResultant A B ≠ 0 ↔ IsAdmissible (A, B)

end YeChenII.ClResultantSpec
