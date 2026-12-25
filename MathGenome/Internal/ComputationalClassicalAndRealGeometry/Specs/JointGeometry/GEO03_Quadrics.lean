import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_Projective
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.Algebra.Polynomial.Roots

/-! Shared coordinate models for the affine and projective quadratic equations of GEO-03. -/

open Matrix

namespace JointGeometry.QuadricsSpec

/-- Coefficients of a real polynomial of degree at most two. -/
structure AffineCoefficients (ι : Type*) where
  A : Matrix ι ι ℝ
  symmetric : A.IsSymm
  b : ι → ℝ
  c : ℝ

/-- The type of real affine quadratic equations in fixed coordinates. -/
abbrev AffineQuadric := AffineCoefficients

section Affine

variable {ι : Type*} [Fintype ι]

/-- The value of the polynomial, including its constant term. -/
def affineEval (q : AffineQuadric ι) (x : ι → ℝ) : ℝ :=
  x ⬝ᵥ (q.A *ᵥ x) + 2 * (q.b ⬝ᵥ x) + q.c

def IsCritical (q : AffineQuadric ι) (x : ι → ℝ) : Prop :=
  q.A *ᵥ x + q.b = 0

/-- Euclidean changes of axes preserve the standard coordinate dot product. -/
def IsOrthogonal (R : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)) : Prop :=
  ∀ x y, R x ⬝ᵥ R y = x ⬝ᵥ y

/-- Equality of polynomial values at every input after an invertible affine substitution. -/
def AffineEquivalent (q r : AffineQuadric ι) : Prop :=
  ∃ (L : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)) (t : ι → ℝ),
    ∀ x, affineEval r x = affineEval q (L x + t)

def EuclideanEquivalent (q r : AffineQuadric ι) : Prop :=
  ∃ (R : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)) (t : ι → ℝ),
    IsOrthogonal R ∧ ∀ x, affineEval r x = affineEval q (R x + t)

def ScaledAffineEquivalent (q r : AffineQuadric ι) : Prop :=
  ∃ (L : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)) (t : ι → ℝ) (μ : ℝ),
    μ ≠ 0 ∧ ∀ x, affineEval r x = μ * affineEval q (L x + t)

def ScaledEuclideanEquivalent (q r : AffineQuadric ι) : Prop :=
  ∃ (R : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)) (t : ι → ℝ) (μ : ℝ),
    IsOrthogonal R ∧ μ ≠ 0 ∧ ∀ x, affineEval r x = μ * affineEval q (R x + t)

/-- All eigenvalues of the quadratic part with algebraic multiplicity, including zero. -/
noncomputable def eigenvalueMultiset [DecidableEq ι] (q : AffineQuadric ι) : Multiset ℝ :=
  q.A.charpoly.roots

end Affine

section Homogeneous

variable {K ι : Type*} [Field K]

/-- The vector space of symmetric matrices of homogeneous quadratic forms. -/
def symmetricMatrices (K ι : Type*) [Field K] : Submodule K (Matrix ι ι K) where
  carrier := { H | H.IsSymm }
  zero_mem' := Matrix.isSymm_zero
  add_mem' := Matrix.IsSymm.add
  smul_mem' a _ h := h.smul a

/-- A homogeneous quadratic form in coordinates, allowing the zero form. -/
abbrev HomogeneousQuadric (K ι : Type*) [Field K] : Type _ := symmetricMatrices K ι

/-- An equation up to nonzero scalar, represented by a nonzero homogeneous form. -/
def ProjectiveEquation (K ι : Type*) [Field K] :=
  Projectivization K (HomogeneousQuadric K ι)

variable [Fintype ι]

/-- The symmetric pairing underlying the homogeneous quadratic form. -/
def pairing (H : HomogeneousQuadric K ι) (x y : ι → K) : K :=
  x ⬝ᵥ ((H : Matrix ι ι K) *ᵥ y)

def homogeneousEval (H : HomogeneousQuadric K ι) (x : ι → K) : K :=
  pairing H x x

/-- The homogeneous zero set in projective space. -/
def zeroLocus (H : HomogeneousQuadric K ι) : Set (Projectivization K (ι → K)) :=
  {p | ∃ (x : ι → K) (hx : x ≠ 0), Projectivization.mk K x hx = p ∧ homogeneousEval H x = 0}

/-- The locus of the projective equation. -/
noncomputable def projectiveLocus (E : ProjectiveEquation K ι) :
    Set (Projectivization K (ι → K)) :=
  zeroLocus (Projectivization.rep E)

/-- Degree-one term of the homogeneous form in a displacement at `x`. -/
def linearTerm (H : HomogeneousQuadric K ι) (x : ι → K) : (ι → K) →ₗ[K] K :=
  (2 : K) • ((dotProductBilin K K x).comp (H : Matrix ι ι K).mulVecLin)

/-- At a nonzero isotropic representative, the vector subspace defining the tangent. -/
def tangentSpace (H : HomogeneousQuadric K ι) (x : ι → K) : Submodule K (ι → K) :=
  (linearTerm H x).ker

/-- The symmetric matrix of the form is invertible. -/
def IsNonsingular [DecidableEq ι] (H : HomogeneousQuadric K ι) : Prop :=
  IsUnit (H : Matrix ι ι K)

end Homogeneous

def affineEvalInjective : Prop :=
  ∀ {ι : Type*} [Fintype ι], Function.Injective (@affineEval ι _)

def eigenvalueMultisetCard : Prop :=
  ∀ {ι : Type*} [Fintype ι] [DecidableEq ι] (q : AffineQuadric ι),
    (eigenvalueMultiset q).card = Fintype.card ι

def linearTermExpansion : Prop :=
  ∀ {K ι : Type*} [Field K] [Fintype ι] (H : HomogeneousQuadric K ι)
      (x y : ι → K) (s : K),
    homogeneousEval H (x + s • y) =
      homogeneousEval H x + s * linearTerm H x y + s ^ 2 * homogeneousEval H y

def memZeroLocusMk : Prop :=
  ∀ {K ι : Type*} [Field K] [Fintype ι] (H : HomogeneousQuadric K ι)
      (x : ι → K) (hx : x ≠ 0),
    Projectivization.mk K x hx ∈ zeroLocus H ↔ homogeneousEval H x = 0

def projectiveLocusMk : Prop :=
  ∀ {K ι : Type*} [Field K] [Fintype ι] (H : HomogeneousQuadric K ι) (hH : H ≠ 0),
    projectiveLocus (Projectivization.mk K H hH) = zeroLocus H

/-! Types used by the independent bindings. -/

set_option linter.checkUnivs false

universe u v

def affineQuadricType := Type u → Type u

def affineEvalType := ∀ {ι : Type u} [Fintype ι], AffineQuadric ι → (ι → ℝ) → ℝ

def isCriticalType := ∀ {ι : Type u} [Fintype ι], AffineQuadric ι → (ι → ℝ) → Prop

def isOrthogonalType :=
  ∀ {ι : Type u} [Fintype ι], ((ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)) → Prop

def affineEquivalenceType := ∀ {ι : Type u} [Fintype ι], AffineQuadric ι → AffineQuadric ι → Prop

def eigenvalueMultisetType :=
  ∀ {ι : Type u} [Fintype ι] [DecidableEq ι], AffineQuadric ι → Multiset ℝ

def symmetricMatricesType :=
  ∀ (K : Type u) (ι : Type v) [Field K], Submodule K (Matrix ι ι K)

def homogeneousQuadricType := ∀ (K : Type u) (_ι : Type v) [Field K], Type (max u v)

def pairingType :=
  ∀ {K : Type u} {ι : Type v} [Field K] [Fintype ι], HomogeneousQuadric K ι →
    (ι → K) → (ι → K) → K

def homogeneousEvalType :=
  ∀ {K : Type u} {ι : Type v} [Field K] [Fintype ι], HomogeneousQuadric K ι → (ι → K) → K

def zeroLocusType :=
  ∀ {K : Type u} {ι : Type v} [Field K] [Fintype ι], HomogeneousQuadric K ι →
    Set (Projectivization K (ι → K))

def projectiveLocusType :=
  ∀ {K : Type u} {ι : Type v} [Field K] [Fintype ι], ProjectiveEquation K ι →
    Set (Projectivization K (ι → K))

def linearTermType :=
  ∀ {K : Type u} {ι : Type v} [Field K] [Fintype ι], HomogeneousQuadric K ι →
    (ι → K) → (ι → K) →ₗ[K] K

def tangentSpaceType :=
  ∀ {K : Type u} {ι : Type v} [Field K] [Fintype ι], HomogeneousQuadric K ι →
    (ι → K) → Submodule K (ι → K)

def isNonsingularType :=
  ∀ {K : Type u} {ι : Type v} [Field K] [Fintype ι] [DecidableEq ι],
    HomogeneousQuadric K ι → Prop

end JointGeometry.QuadricsSpec
