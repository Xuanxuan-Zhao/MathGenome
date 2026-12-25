import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_C02_02
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv

namespace JointGeometry.InfinitySpec

open ProjectiveSpec RightChartSpec

/-! We order the homogeneous coordinates as `(t, x)` to use the common chart.
Taking `T = Fin n → ℝ` gives the real homogeneous coordinates of GEO03-C03-04. -/

/-- A homogeneous representative stabilizes the projective hyperplane at infinity
exactly when it has the indicated invertible block form. -/
def stabilizerBlockForm : Prop :=
  ∀ {T : Type*} [AddCommGroup T] [Module ℝ T] (e : (ℝ × T) ≃ₗ[ℝ] (ℝ × T)),
    (∀ p, projectivity e p ∈ pointSet infinity ↔ p ∈ pointSet infinity) ↔
      ∃ (L : T ≃ₗ[ℝ] T) (a : T) (γ : ℝ), γ ≠ 0 ∧
        ∀ (t : ℝ) (x : T), e (t, x) = (γ * t, L x + t • a)

/-- In the chart `[1:x]` the block form induces an affine equivalence
with the displayed normalized linear and translation terms. -/
def blockChartAction : Prop :=
  ∀ {T : Type*} [AddCommGroup T] [Module ℝ T] (e : (ℝ × T) ≃ₗ[ℝ] (ℝ × T)) (L : T ≃ₗ[ℝ] T) (a : T) (γ : ℝ),
    γ ≠ 0 → (∀ (t : ℝ) (x : T), e (t, x) = (γ * t, L x + t • a)) →
    ∃ A : T ≃ᵃ[ℝ] T, ∀ x : T,
      A x = γ⁻¹ • L x + γ⁻¹ • a ∧ projectivity e (finitePoint x) = finitePoint (A x)

/-- Every invertible affine coordinate change has its normalized homogeneous lift. -/
def affineLift : Prop :=
  ∀ {T : Type*} [AddCommGroup T] [Module ℝ T] (A : T ≃ᵃ[ℝ] T), ∃ e : (ℝ × T) ≃ₗ[ℝ] (ℝ × T),
    (∀ (t : ℝ) (x : T), e (t, x) = (t, A.linear x + t • A 0)) ∧
    (∀ p, projectivity e p ∈ pointSet infinity ↔ p ∈ pointSet infinity) ∧
    ∀ x : T, projectivity e (finitePoint x) = finitePoint (A x)

end JointGeometry.InfinitySpec
