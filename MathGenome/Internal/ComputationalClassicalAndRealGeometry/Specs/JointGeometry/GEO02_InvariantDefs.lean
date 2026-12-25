import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_PolynomialDefs
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.PowerSeries.Basic

namespace JointGeometry.GEO02.Invariants

universe u v

/-- Matrices in the variable basis of the degree-one polynomials. The group law
ensures that the matrix of the inverse group element is the inverse matrix. -/
abbrev MatrixRepresentation (k : Type u) [Field k] (n : ℕ) (G : Type v) [Group G] :=
  G →* Matrix (Fin n) (Fin n) k

/-- The input list has a position for every group element. Its entries are exact
scalar codes for the matrix in the basis of degree-one polynomials. -/
structure MatrixGroupInput (k : Type u) [Field k] (n : ℕ) (G : Type v) [Group G]
    (effective : JointGeometry.EffectiveField k) where
  representation : MatrixRepresentation k n G
  codes : List (Fin n → Fin n → ℕ)
  index : G ≃ Fin codes.length
  decode_correct (g : G) (i j : Fin n) :
    effective.toEffectiveRing.toScalarCoding.decode (codes.get (index g) i j) =
      some (representation g i j)

/-- The input list enumerates the group without repetition of group elements. -/
abbrev MatrixGroupInput.fintype {k : Type u} [Field k] {n : ℕ} {G : Type v} [Group G]
    {effective : JointGeometry.EffectiveField k}
    (input : MatrixGroupInput k n G effective) : Fintype G :=
  Fintype.ofEquiv _ input.index.symm

noncomputable section

open MvPolynomial

variable {k : Type u} [Field k] {n : ℕ} {G : Type v} [Group G]

/-- Extend a matrix on degree one by substituting its columns for the variables. -/
def substitution (M : Matrix (Fin n) (Fin n) k) :
    MvPolynomial (Fin n) k →ₐ[k] MvPolynomial (Fin n) k :=
  aeval fun j => ∑ i : Fin n, M i j • X i

/-- The subalgebra of polynomials fixed by every group element. -/
def fixedSubalgebra (A : MatrixRepresentation k n G) :
    Subalgebra k (MvPolynomial (Fin n) k) where
  carrier := {f | ∀ g, substitution (A g) f = f}
  mul_mem' := by
    intro f h hf hh g
    rw [map_mul, hf g, hh g]
  add_mem' := by
    intro f h hf hh g
    rw [map_add, hf g, hh g]
  algebraMap_mem' r g := (substitution (A g)).commutes r
  zero_mem' g := map_zero (substitution (A g))
  one_mem' g := map_one (substitution (A g))

/-- The homogeneous component in degree `d`. -/
abbrev degreePiece (k : Type u) [Field k] (n d : ℕ) :
    Submodule k (MvPolynomial (Fin n) k) :=
  homogeneousSubmodule (Fin n) k d

/-- The fixed subspace inside the homogeneous component in degree `d`. -/
def degreeFixed (A : MatrixRepresentation k n G) (d : ℕ) :
    Submodule k (degreePiece k n d) :=
  (fixedSubalgebra A).toSubmodule.comap (degreePiece k n d).subtype

/-- Averaging over the whole group, with projection properties in the case
where the group order is invertible in the field. -/
def reynolds [Fintype G] (A : MatrixRepresentation k n G) :
    MvPolynomial (Fin n) k →ₗ[k] MvPolynomial (Fin n) k :=
  ((Fintype.card G : k)⁻¹) • ∑ g : G, (substitution (A g)).toLinearMap

/-- The integer dimension of the degree-`d` fixed subspace. -/
def hilbertCoefficient (A : MatrixRepresentation k n G) (d : ℕ) : ℕ :=
  Module.finrank k (degreeFixed A d)

/-- The Hilbert series with the integer dimensions cast to the base field. -/
def hilbertSeries (A : MatrixRepresentation k n G) : PowerSeries k :=
  PowerSeries.mk fun d => (hilbertCoefficient A d : k)

/-- The polynomial denominator `det(I - t M)` for a degree-one matrix. -/
def molienDenominator (M : Matrix (Fin n) (Fin n) k) : Polynomial k :=
  Matrix.det ((1 : Matrix (Fin n) (Fin n) (Polynomial k)) -
    (Polynomial.X : Polynomial k) • M.map Polynomial.C)

end

end JointGeometry.GEO02.Invariants

namespace Specs.GEO02.InvariantDefs

open JointGeometry.GEO02.Invariants

universe u v

set_option linter.checkUnivs false

def matrixRepresentationType := ∀ (k : Type u) [Field k] (_n : ℕ) (G : Type v) [Group G],
  Type (max u v)

def matrixGroupInputType := ∀ (k : Type u) [Field k] (_n : ℕ) (G : Type v) [Group G],
  JointGeometry.EffectiveField k → Type (max u v)

abbrev matrixGroupInputValue : matrixGroupInputType := @MatrixGroupInput

def inputFintypeType := ∀ {k : Type u} [Field k] {n : ℕ} {G : Type v} [Group G]
  {effective : JointGeometry.EffectiveField k}, MatrixGroupInput k n G effective → Fintype G

def substitutionType := ∀ {k : Type u} [Field k] {n : ℕ},
  Matrix (Fin n) (Fin n) k → (MvPolynomial (Fin n) k →ₐ[k] MvPolynomial (Fin n) k)

def fixedSubalgebraType := ∀ {k : Type u} [Field k] {n : ℕ} {G : Type v} [Group G],
  MatrixRepresentation k n G → Subalgebra k (MvPolynomial (Fin n) k)

def degreePieceType := ∀ (k : Type u) [Field k] (n : ℕ), ℕ →
  Submodule k (MvPolynomial (Fin n) k)

def degreeFixedType := ∀ {k : Type u} [Field k] {n : ℕ} {G : Type v} [Group G],
  MatrixRepresentation k n G → ∀ d, Submodule k (degreePiece k n d)

def reynoldsType := ∀ {k : Type u} [Field k] {n : ℕ} {G : Type v} [Group G] [Fintype G],
  MatrixRepresentation k n G → (MvPolynomial (Fin n) k →ₗ[k] MvPolynomial (Fin n) k)

def hilbertCoefficientType := ∀ {k : Type u} [Field k] {n : ℕ} {G : Type v} [Group G],
  MatrixRepresentation k n G → ℕ → ℕ

def hilbertSeriesType := ∀ {k : Type u} [Field k] {n : ℕ} {G : Type v} [Group G],
  MatrixRepresentation k n G → PowerSeries k

def molienDenominatorType := ∀ {k : Type u} [Field k] {n : ℕ},
  Matrix (Fin n) (Fin n) k → Polynomial k

end Specs.GEO02.InvariantDefs
