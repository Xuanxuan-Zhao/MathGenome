import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.Polynomial.Basic

/-! The ordered matrices and coefficient maps in GEO02-C01-07. -/

namespace JointGeometry.SubresultantSpec

noncomputable section

open Polynomial

variable {R : Type*} [CommRing R]

/-- The number of rows in the truncated Sylvester coefficient matrix. -/
abbrev rowCount (m n j : ℕ) : ℕ := (n - j) + (m - j)

/-- The number of coefficients, including the constant coefficient. -/
abbrev columnCount (m n j : ℕ) : ℕ := m + n - j

/-- The increasing shifts of f, followed by the increasing shifts of g. -/
def rowPolynomial (f g : R[X]) (m n j : ℕ) (r : Fin (rowCount m n j)) : R[X] :=
  Fin.addCases (fun k : Fin (n - j) => X ^ k.val * f)
    (fun k : Fin (m - j) => X ^ k.val * g) r

/-- The matrix U_j, with each row read from highest to lowest degree.
For the source construction, m and n are the degrees of f and g, and j < n ≤ m. -/
def coefficientMatrix (f g : R[X]) (m n j : ℕ) :
    Matrix (Fin (rowCount m n j)) (Fin (columnCount m n j)) R :=
  Matrix.of fun r c => (rowPolynomial f g m n j r).coeff c.rev.val

/-- Take the columns above degree j in their original order, then take
the column of degree i. -/
def minorColumn {m n j : ℕ} (hm : n ≤ m) (hj : j < n)
    (i : Fin (j + 1)) (c : Fin (rowCount m n j)) : Fin (columnCount m n j) :=
  if c.val + 1 < rowCount m n j then
    ⟨c.val, by dsimp [rowCount, columnCount] at *; omega⟩
  else
    ⟨columnCount m n j - 1 - i.val, by
      have hi := i.isLt
      dsimp [columnCount] at *
      omega⟩

/-- The ordered square submatrix used for D_{j,i}. -/
def minorMatrix (f g : R[X]) {m n j : ℕ} (hm : n ≤ m) (hj : j < n) (i : Fin (j + 1)) :
    Matrix (Fin (rowCount m n j)) (Fin (rowCount m n j)) R :=
  (coefficientMatrix f g m n j).submatrix id (minorColumn hm hj i)

/-- The determinant D_{j,i}. -/
def minorDet (f g : R[X]) {m n j : ℕ} (hm : n ≤ m) (hj : j < n) (i : Fin (j + 1)) : R :=
  (minorMatrix f g hm hj i).det

/-- The subresultant polynomial D_j. -/
def subresultantPolynomial (f g : R[X]) {m n j : ℕ} (hm : n ≤ m) (hj : j < n) : R[X] :=
  ∑ i : Fin (j + 1), monomial i.val (minorDet f g hm hj i)

/-- The bounded multiplier space. Polynomial.degreeLT uses the degree
with value ⊥ at zero, so the zero multiplier is included in each factor. -/
abbrev Multipliers (R : Type*) [CommRing R] (m n j : ℕ) :=
  degreeLT R (n - j) × degreeLT R (m - j)

/-- Send the bounded multipliers (a,b) to a*f + b*g. -/
def combination (f g : R[X]) (m n j : ℕ) : Multipliers R m n j →ₗ[R] R[X] where
  toFun ab := ab.1.val * f + ab.2.val * g
  map_add' a b := by
    change (a.1.val + b.1.val) * f + (a.2.val + b.2.val) * g =
      (a.1.val * f + a.2.val * g) + (b.1.val * f + b.2.val * g)
    simp only [add_mul]
    ac_rfl
  map_smul' r ab := by
    change (r • ab.1.val) * f + (r • ab.2.val) * g =
      r • (ab.1.val * f + ab.2.val * g)
    rw [smul_add, smul_mul_assoc, smul_mul_assoc]

/-- The coefficients of the combination in the order of all columns of U_j. -/
def coefficientCombination (f g : R[X]) (m n j : ℕ) :
    Multipliers R m n j →ₗ[R] (Fin (columnCount m n j) → R) :=
  LinearMap.pi fun c => (lcoeff R c.rev.val).comp (combination f g m n j)

/-- The projection of the combination onto the columns of degrees at least
j, in descending order. The last column is of degree j. -/
def truncatedCombination (f g : R[X]) {m n j : ℕ} (hm : n ≤ m) (hj : j < n) :
    Multipliers R m n j →ₗ[R] (Fin (rowCount m n j) → R) :=
  LinearMap.pi fun c =>
    (lcoeff R (minorColumn hm hj (Fin.last j) c).rev.val).comp (combination f g m n j)

universe u

def rowPolynomialType :=
  ∀ {R : Type u} [CommRing R] (_f _g : R[X]) (m n j : ℕ), Fin (rowCount m n j) → R[X]

def coefficientMatrixType :=
  ∀ {R : Type u} [CommRing R] (_f _g : R[X]) (m n j : ℕ),
    Matrix (Fin (rowCount m n j)) (Fin (columnCount m n j)) R

def minorColumnType :=
  ∀ {m n j : ℕ}, n ≤ m → j < n → Fin (j + 1) →
    Fin (rowCount m n j) → Fin (columnCount m n j)

def minorMatrixType :=
  ∀ {R : Type u} [CommRing R] (_f _g : R[X]) {m n j : ℕ}, n ≤ m → j < n →
    Fin (j + 1) → Matrix (Fin (rowCount m n j)) (Fin (rowCount m n j)) R

def minorDetType :=
  ∀ {R : Type u} [CommRing R] (_f _g : R[X]) {m n j : ℕ}, n ≤ m → j < n → Fin (j + 1) → R

def subresultantPolynomialType :=
  ∀ {R : Type u} [CommRing R] (_f _g : R[X]) {m n j : ℕ}, n ≤ m → j < n → R[X]

def combinationType :=
  ∀ {R : Type u} [CommRing R] (_f _g : R[X]) (m n j : ℕ), Multipliers R m n j →ₗ[R] R[X]

def coefficientCombinationType :=
  ∀ {R : Type u} [CommRing R] (_f _g : R[X]) (m n j : ℕ),
    Multipliers R m n j →ₗ[R] (Fin (columnCount m n j) → R)

def truncatedCombinationType :=
  ∀ {R : Type u} [CommRing R] (_f _g : R[X]) {m n j : ℕ}, n ≤ m → j < n →
    Multipliers R m n j →ₗ[R] (Fin (rowCount m n j) → R)

end

end JointGeometry.SubresultantSpec
