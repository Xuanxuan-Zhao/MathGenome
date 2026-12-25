import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_MonomialCount
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Data.Finset.Max
import Mathlib.LinearAlgebra.Matrix.ToLin

namespace JointGeometry.BoundedIdeal

open MonomialCount
open scoped Matrix

abbrev Poly (k : Type*) [Field k] (n : ℕ) := MvPolynomial (Fin n) k

abbrev Row (n B : ℕ) := ↥(exponentsUpTo n B)

/-- A generator of degree above the bound supplies an empty set of columns. -/
def columnExponents {k : Type*} [Field k] {n : ℕ} (B : ℕ) (f : Poly k n) :
    Finset (Fin n → ℕ) :=
  if f.totalDegree ≤ B then exponentsUpTo n (B - f.totalDegree) else ∅

abbrev Col {k : Type*} [Field k] {n s : ℕ} (B : ℕ) (f : Fin s → Poly k n) :=
  Σ i : Fin s, ↥(columnExponents B (f i))

/-- Interpret a finite exponent vector as a finitely supported monomial index. -/
def exponent {n : ℕ} (a : Fin n → ℕ) : Fin n →₀ ℕ :=
  Finsupp.mk (Finset.univ.filter fun j => a j ≠ 0) a (by simp)

/-- The coefficient of the target at each monomial of degree at most the bound. -/
def targetVector {k : Type*} [Field k] {n B : ℕ} (h : Poly k n) (r : Row n B) : k :=
  h.coeff (exponent r.val)

/-- Multiplication by a monomial shifts its generator's coefficient indices. -/
def coefficientMatrix {k : Type*} [Field k] {n s : ℕ} (B : ℕ)
    (f : Fin s → Poly k n) : Matrix (Row n B) (Col B f) k :=
  Matrix.of fun r c =>
    if ∀ j, c.2.val j ≤ r.val j then (f c.1).coeff (exponent fun j => r.val j - c.2.val j)
    else 0

/-- Convert the entries of a coefficient solution to multiplier polynomials. -/
noncomputable def multipliers {k : Type*} [Field k] {n s : ℕ} {B : ℕ}
    {f : Fin s → Poly k n} (x : Col B f → k) (i : Fin s) : Poly k n :=
  ∑ a : ↥(columnExponents B (f i)), MvPolynomial.monomial (exponent a.val) (x ⟨i, a⟩)

def IsWitness {k : Type*} [Field k] {n s : ℕ} (B : ℕ)
    (f : Fin s → Poly k n) (h : Poly k n) (v : Fin s → Poly k n) : Prop :=
  h = ∑ i, v i * f i ∧ ∀ i, v i * f i ≠ 0 → (v i * f i).totalDegree ≤ B

/-- Eliminate the first equation using its first nonzero coefficient, then back-substitute.
The recursion removes one row at each call. -/
def solve {k : Type*} [Field k] [DecidableEq k] {c : ℕ} :
    (r : ℕ) → Matrix (Fin r) (Fin c) k → (Fin r → k) → Option (Fin c → k)
  | 0, _, _ => some 0
  | r + 1, A, b =>
    let pivots := Finset.univ.filter fun j => A 0 j ≠ 0
    if hp : pivots.Nonempty then
      let j := pivots.min' hp
      let a := A 0 j
      (solve r (Matrix.of fun i l => A i.succ l - (A i.succ j / a) * A 0 l)
        (fun i => b i.succ - (A i.succ j / a) * b 0)).map fun x =>
          x + Pi.single j ((b 0 - (A *ᵥ x) 0) / a)
    else if b 0 = 0 then
      solve r (Matrix.of fun i j => A i.succ j) (fun i => b i.succ)
    else none

namespace Specs

def rowCount : Prop :=
  ∀ n B, Fintype.card (Row n B) = Nat.choose (n + B) n

def columnCount : Prop :=
  ∀ {k : Type*} [Field k] {n : ℕ} (B : ℕ) (f : Poly k n),
    (columnExponents B f).card =
      if f.totalDegree ≤ B then Nat.choose (n + (B - f.totalDegree)) n else 0

def matrixEntry : Prop :=
  ∀ {k : Type*} [Field k] {n s : ℕ} (B : ℕ) (f : Fin s → Poly k n)
    (r : Row n B) (c : Col B f),
    coefficientMatrix B f r c =
      (MvPolynomial.monomial (exponent c.2.val) 1 * f c.1).coeff (exponent r.val)

def witnessIff : Prop :=
  ∀ {k : Type*} [Field k] {n s : ℕ} (B : ℕ) (f : Fin s → Poly k n)
    (h : Poly k n), (∀ i, f i ≠ 0) →
    ((∃ v, IsWitness B f h v) ↔
      h.totalDegree ≤ B ∧
      targetVector (B := B) h ∈ Submodule.span k (Set.range (coefficientMatrix B f).col))

def reconstruct : Prop :=
  ∀ {k : Type*} [Field k] {n s : ℕ} (B : ℕ) (f : Fin s → Poly k n)
    (h : Poly k n) (x : Col B f → k), h.totalDegree ≤ B →
    ((coefficientMatrix B f) *ᵥ x = targetVector h ↔ IsWitness B f h (multipliers x))

def checkWitness : Prop :=
  ∀ {k : Type*} [Field k] {n s : ℕ} (B : ℕ) (f : Fin s → Poly k n)
    (h : Poly k n) (v : Fin s → Poly k n),
    IsWitness B f h v ↔
      (∀ a : Fin n →₀ ℕ, h.coeff a = ∑ i, (v i * f i).coeff a) ∧
        ∀ i, (v i * f i).totalDegree ≤ B

def solveCorrect : Prop :=
  ∀ {k : Type*} [Field k] [DecidableEq k] {r c : ℕ}
    (A : Matrix (Fin r) (Fin c) k) (b : Fin r → k),
    (∀ x, solve r A b = some x → A *ᵥ x = b) ∧
      (solve r A b = none ↔ ¬ ∃ x, A *ᵥ x = b)

def descends : Prop :=
  ∀ {k K : Type*} [Field k] [Field K] (φ : k →+* K) {n s : ℕ} (B : ℕ)
    (f : Fin s → Poly k n) (h : Poly k n), (∀ i, f i ≠ 0) →
    (∃ v, IsWitness B (fun i => MvPolynomial.map φ (f i)) (MvPolynomial.map φ h) v) →
    ∃ v, IsWitness B f h v

end Specs
end JointGeometry.BoundedIdeal
