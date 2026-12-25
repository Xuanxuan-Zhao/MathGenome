import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.BigOperators.Ring.Multiset
import Mathlib.Data.Multiset.Count
import Mathlib.Data.Rat.Cast.CharZero

namespace JointGeometry.SignMatrix.Specs

open scoped BigOperators Matrix

/-- A sign code of 0, 1 or 2 denotes respectively −1, 0 or 1. -/
def signValue : Fin 3 → ℤ := ![-1, 0, 1]

abbrev ExponentVector (s : ℕ) := Fin s → Fin 3
abbrev SignVector (s : ℕ) := Fin s → Fin 3

def singleMatrix : Matrix (Fin 3) (Fin 3) ℚ :=
  fun e σ => (signValue σ : ℚ) ^ (e : ℕ)

/-- Rows give the coefficients of the three sign indicator polynomials. -/
def singleInverse : Matrix (Fin 3) (Fin 3) ℚ :=
  !![0, -(1/2), 1/2; 1, 0, -1; 0, 1/2, 1/2]

def matrix (s : ℕ) : Matrix (ExponentVector s) (SignVector s) ℚ :=
  fun e σ => ∏ i, singleMatrix (e i) (σ i)

def inverse (s : ℕ) : Matrix (SignVector s) (ExponentVector s) ℚ :=
  fun σ e => ∏ i, singleInverse (σ i) (e i)

/-- The power sum of the multiset counts every occurrence, using (0^0=1). -/
def powerSums {s : ℕ} (m : Multiset (SignVector s)) (e : ExponentVector s) : ℤ :=
  (m.map fun σ => ∏ i, signValue (σ i) ^ (e i : ℕ)).sum

def recover {s : ℕ} (T : ExponentVector s → ℤ) (σ : SignVector s) : ℚ :=
  ∑ e, inverse s σ e * (T e : ℚ)

def SignValueType := Fin 3 → ℤ
def SingleMatrixType := Matrix (Fin 3) (Fin 3) ℚ
def MatrixType := ∀ s : ℕ, Matrix (ExponentVector s) (SignVector s) ℚ
def InverseType := ∀ s : ℕ, Matrix (SignVector s) (ExponentVector s) ℚ
def PowerSumsType := ∀ {s : ℕ}, Multiset (SignVector s) → ExponentVector s → ℤ
def RecoverType := ∀ {s : ℕ}, (ExponentVector s → ℤ) → SignVector s → ℚ

def SignValueCodes : Prop :=
  ∀ z : ℤ, (z = -1 ∨ z = 0 ∨ z = 1) ↔ ∃! j : Fin 3, signValue j = z

def SingleDeterminant : Prop := singleMatrix.det = 2

def LeftInverse : Prop :=
  ∀ s : ℕ, inverse s * matrix s = (1 : Matrix (SignVector s) (SignVector s) ℚ)

def RightInverse : Prop :=
  ∀ s : ℕ, matrix s * inverse s = (1 : Matrix (ExponentVector s) (ExponentVector s) ℚ)

def RecoverIntegerWeights : Prop :=
  ∀ (s : ℕ) (n : SignVector s → ℤ) (σ : SignVector s),
    recover (fun e => ∑ τ, n τ * ∏ i, signValue (τ i) ^ (e i : ℕ)) σ = (n σ : ℚ)

def RecoverMultiplicities : Prop :=
  ∀ (s : ℕ) (m : Multiset (SignVector s)) (σ : SignVector s),
    recover (powerSums m) σ = (m.count σ : ℚ)

end JointGeometry.SignMatrix.Specs
