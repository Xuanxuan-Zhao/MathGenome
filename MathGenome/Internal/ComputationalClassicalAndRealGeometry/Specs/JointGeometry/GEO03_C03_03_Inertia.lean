import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_Quadrics
import MathGenome.Internal.Specs.D05.M11.Inertia
import Mathlib.LinearAlgebra.QuadraticForm.Real

/-! Real quadratic-form inertia for GEO03-C03-03. -/

namespace JointGeometry.InertiaSpec

open Module
open scoped BigOperators

universe u v

/-- Positive, negative and zero coordinate blocks, in that order. -/
abbrev Coordinates := Specs.D05.M11.Inertia.MaximalPositive.Coordinates ℝ

variable {V : Type u} [AddCommGroup V] [Module ℝ V]

/-- Signed sums of squares in the displayed coordinates. The last block is free. -/
def IsSignedNormalForm (Q : QuadraticForm ℝ V) {p m z : ℕ}
    (e : V ≃ₗ[ℝ] Coordinates p m z) : Prop :=
  ∀ x, Q x = (∑ i, (e x).1 i ^ 2) - ∑ j, (e x).2.1 j ^ 2

/-- The attained maximal positive and negative dimensions, and the dimension of
the kernel of the polarized pairing. -/
def HasIndices (Q : QuadraticForm ℝ V) (p m z : ℕ) : Prop :=
  IsGreatest {d : ℕ | ∃ U : Submodule ℝ V,
    (∀ x ∈ U, x ≠ 0 → 0 < Q x) ∧ finrank ℝ U = d} p ∧
  IsGreatest {d : ℕ | ∃ U : Submodule ℝ V,
    (∀ x ∈ U, x ≠ 0 → Q x < 0) ∧ finrank ℝ U = d} m ∧
  finrank ℝ (LinearMap.ker Q.associated) = z

def isSignedNormalFormType :=
  ∀ {V : Type u} [AddCommGroup V] [Module ℝ V] (_Q : QuadraticForm ℝ V) {p m z : ℕ},
    (V ≃ₗ[ℝ] Coordinates p m z) → Prop

def hasIndicesType :=
  ∀ {V : Type u} [AddCommGroup V] [Module ℝ V], QuadraticForm ℝ V → ℕ → ℕ → ℕ → Prop

def normalFormExists : Prop :=
  ∀ {V : Type u} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (Q : QuadraticForm ℝ V),
    ∃ p m z : ℕ, ∃ e : V ≃ₗ[ℝ] Coordinates p m z, IsSignedNormalForm Q e

def normalFormIffIndices : Prop :=
  ∀ {V : Type u} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (Q : QuadraticForm ℝ V) (p m z : ℕ),
    (∃ e : V ≃ₗ[ℝ] Coordinates p m z, IsSignedNormalForm Q e) ↔ HasIndices Q p m z

def indicesUnique : Prop :=
  ∀ {V : Type u} [AddCommGroup V] [Module ℝ V] (Q : QuadraticForm ℝ V)
    {p m z p' m' z' : ℕ},
    HasIndices Q p m z → HasIndices Q p' m' z' → p = p' ∧ m = m' ∧ z = z'

def congruenceIff : Prop :=
  ∀ {V W : Type u} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
    (Q : QuadraticForm ℝ V) (R : QuadraticForm ℝ W) {p m z p' m' z' : ℕ},
    HasIndices Q p m z → HasIndices R p' m' z' →
    ((∃ e : V ≃ₗ[ℝ] W, ∀ x, Q x = R (e x)) ↔ p = p' ∧ m = m' ∧ z = z')

def indicesSmulPos : Prop :=
  ∀ {V : Type u} [AddCommGroup V] [Module ℝ V] (Q : QuadraticForm ℝ V)
    {c : ℝ} {p m z : ℕ}, 0 < c → HasIndices Q p m z → HasIndices (c • Q) p m z

def indicesSmulNeg : Prop :=
  ∀ {V : Type u} [AddCommGroup V] [Module ℝ V] (Q : QuadraticForm ℝ V)
    {c : ℝ} {p m z : ℕ}, c < 0 → HasIndices Q p m z → HasIndices (c • Q) m p z

def matrixQuadraticEval : Prop :=
  ∀ {ι : Type v} [Fintype ι] [DecidableEq ι] (H : QuadricsSpec.HomogeneousQuadric ℝ ι)
    (x : ι → ℝ), (H : Matrix ι ι ℝ).toQuadraticForm' x = QuadricsSpec.homogeneousEval H x

def matrixQuadraticPairing : Prop :=
  ∀ {ι : Type v} [Fintype ι] [DecidableEq ι] (H : QuadricsSpec.HomogeneousQuadric ℝ ι)
    (x y : ι → ℝ),
    (H : Matrix ι ι ℝ).toQuadraticForm'.associated x y = QuadricsSpec.pairing H x y

end JointGeometry.InertiaSpec
