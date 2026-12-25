import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_C03_03_Inertia
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.BilinearForm

/-! Homogenization and projective classification of real quadratic equations. -/

namespace JointGeometry.QuadricClassificationSpec

open Matrix
open QuadricsSpec (AffineQuadric HomogeneousQuadric ProjectiveEquation
  affineEval homogeneousEval zeroLocus)
open InertiaSpec (HasIndices)

def homogenizeType := ∀ {ι : Type*}, AffineQuadric ι → HomogeneousQuadric ℝ (ι ⊕ Unit)

/-- Adjoin the last row and column corresponding to the homogenizing coordinate. -/
def homogenize : homogenizeType := by
  intro ι q
  refine ⟨fromBlocks q.A (of fun i _ => q.b i) (of fun _ j => q.b j)
    (of fun _ _ => q.c), ?_⟩
  show Matrix.IsSymm _
  apply Matrix.ext
  intro i j
  rcases i with i | i <;> rcases j with j | j
  · exact congrFun (congrFun q.symmetric i) j
  · rfl
  · rfl
  · rfl

def homogenizeEval : Prop :=
  ∀ {ι : Type*} [Fintype ι] (q : AffineQuadric ι) (x : ι → ℝ) (t : ℝ),
    homogeneousEval (homogenize q) (Sum.elim x (fun _ => t)) =
      x ⬝ᵥ (q.A *ᵥ x) + 2 * t * (q.b ⬝ᵥ x) + q.c * t ^ 2

/-- At (t=1), the projective zero locus recovers the affine equation. -/
def affineChart : Prop :=
  ∀ {ι : Type*} [Fintype ι] (q : AffineQuadric ι) (x : ι → ℝ)
    (hx : Sum.elim x (fun (_ : Unit) => (1 : ℝ)) ≠ 0),
    Projectivization.mk ℝ _ hx ∈ zeroLocus (homogenize q) ↔ affineEval q x = 0

/-- At (t=0), the projective zero locus is cut out by the quadratic part. -/
def atInfinity : Prop :=
  ∀ {ι : Type*} [Fintype ι] (q : AffineQuadric ι) (x : ι → ℝ)
    (hx : Sum.elim x (fun (_ : Unit) => (0 : ℝ)) ≠ 0),
    Projectivization.mk ℝ _ hx ∈ zeroLocus (homogenize q) ↔ x ⬝ᵥ (q.A *ᵥ x) = 0

section Inertia

variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
  [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]

def linearClassification : Prop :=
  ∀ {V W : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
    (Q : QuadraticForm ℝ V) (R : QuadraticForm ℝ W) {p m z p' m' z' : ℕ},
    HasIndices Q p m z → HasIndices R p' m' z' →
    ((∃ e : V ≃ₗ[ℝ] W, ∀ x, Q x = R (e x)) ↔ p = p' ∧ m = m' ∧ z = z')

def scaledClassification : Prop :=
  ∀ {V W : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
    (Q : QuadraticForm ℝ V) (R : QuadraticForm ℝ W) {p m z p' m' z' : ℕ},
    HasIndices Q p m z → HasIndices R p' m' z' →
    ((∃ (e : V ≃ₗ[ℝ] W) (a : ℝ), a ≠ 0 ∧ ∀ x, Q x = a * R (e x)) ↔
      z = z' ∧ ((p = p' ∧ m = m') ∨ (p = m' ∧ m = p')))

end Inertia

def equationEquivalentType := ∀ {ι κ : Type*} [Fintype ι] [Fintype κ],
  ProjectiveEquation ℝ ι → ProjectiveEquation ℝ κ → Prop

/-- Equivalence by an invertible substitution and a nonzero scalar on equations
represented in the projectivization of the symmetric matrices. -/
def EquationEquivalent : equationEquivalentType := by
  intro ι κ _ _ E F
  exact ∃ (e : (ι → ℝ) ≃ₗ[ℝ] (κ → ℝ)) (a : ℝ), a ≠ 0 ∧
    ∀ x, homogeneousEval E.rep x = a * homogeneousEval F.rep (e x)

def projectiveClassification : Prop :=
  ∀ {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (H : HomogeneousQuadric ℝ ι) (J : HomogeneousQuadric ℝ κ) (hH : H ≠ 0) (hJ : J ≠ 0)
    {p m z p' m' z' : ℕ},
    HasIndices (H : Matrix ι ι ℝ).toQuadraticForm' p m z →
    HasIndices (J : Matrix κ κ ℝ).toQuadraticForm' p' m' z' →
    (EquationEquivalent (Projectivization.mk ℝ H hH) (Projectivization.mk ℝ J hJ) ↔
      z = z' ∧ ((p = p' ∧ m = m') ∨ (p = m' ∧ m = p')))

end JointGeometry.QuadricClassificationSpec
