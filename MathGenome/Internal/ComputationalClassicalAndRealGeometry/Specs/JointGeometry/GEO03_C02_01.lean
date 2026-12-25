import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_Projective
import Mathlib.LinearAlgebra.Basis.Defs

namespace JointGeometry.ProjectiveIncidenceSpec

open ProjectiveSpec
open scoped BigOperators

section Subspaces

-- A right space over D is represented using the acting division ring K = Dᵐᵒᵖ.
def memPointSetMk : Prop :=
  ∀ {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]
    (U : Submodule K V) (v : V) (hv : v ≠ 0),
    Projectivization.mk K v hv ∈ pointSet U ↔ v ∈ U

def pointSetSubset : Prop :=
  ∀ {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]
    (U W : Submodule K V), pointSet U ⊆ pointSet W ↔ U ≤ W

def pointSetBot : Prop :=
  ∀ {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V],
    pointSet (⊥ : Submodule K V) = ∅

noncomputable def dimensionFormula : Prop :=
  ∀ {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]
    (U : Submodule K V), dimension U = (Module.finrank K U : ℤ) - 1

noncomputable def dimensionBot : Prop :=
  ∀ {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V],
    dimension (⊥ : Submodule K V) = -1

def pointSetSupLeast : Prop :=
  ∀ {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]
    (U W : Submodule K V),
    IsLeast {S | (∃ T : Submodule K V, pointSet T = S) ∧ pointSet U ∪ pointSet W ⊆ S}
      (pointSet (U ⊔ W))

def pointSetInf : Prop :=
  ∀ {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]
    (U W : Submodule K V), pointSet (U ⊓ W) = pointSet U ∩ pointSet W

noncomputable def dimensionSupInf : Prop :=
  ∀ {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (U W : Submodule K V),
    dimension (U ⊔ W) + dimension (U ⊓ W) = dimension U + dimension W

def lineThroughPoints : Prop :=
  ∀ {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (p q : Projectivization K V), p ≠ q →
    IsLine (p.submodule ⊔ q.submodule) ∧
      ∃! L : Submodule K V, IsLine L ∧ p ∈ pointSet L ∧ q ∈ pointSet L

def pointOfPlaneLines : Prop :=
  ∀ {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V] [FiniteDimensional K V],
    Module.finrank K V = 3 →
    ∀ (L M : Submodule K V), IsLine L → IsLine M → L ≠ M →
      ∃ p : Projectivization K V, pointSet L ∩ pointSet M = {p}

end Subspaces

section Covectors

def hyperplaneIffKernel : Prop :=
  ∀ {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (H : Submodule F V),
    IsHyperplane H ↔ ∃ ℓ : V →ₗ[F] F, ℓ ≠ 0 ∧ LinearMap.ker ℓ = H

def kernelEqIff : Prop :=
  ∀ {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (ℓ m : V →ₗ[F] F), ℓ ≠ 0 → m ≠ 0 →
    (LinearMap.ker ℓ = LinearMap.ker m ↔ ∃ a : F, a ≠ 0 ∧ m = a • ℓ)

def incidenceIff : Prop :=
  ∀ {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (ℓ : V →ₗ[F] F) (v : V) (hv : v ≠ 0),
    Projectivization.mk F v hv ∈ pointSet (LinearMap.ker ℓ) ↔ ℓ v = 0

def incidenceInBasis : Prop :=
  ∀ {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {ι : Type*} [Fintype ι] (b : Module.Basis ι F V)
    (ℓ : V →ₗ[F] F) (v : V) (hv : v ≠ 0),
    Projectivization.mk F v hv ∈ pointSet (LinearMap.ker ℓ) ↔
      ∑ i, b.repr v i * ℓ (b i) = 0

def incidenceRepIndependent : Prop :=
  ∀ {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (ℓ m : V →ₗ[F] F) (v w : V) (hv : v ≠ 0) (hw : w ≠ 0),
    Projectivization.mk F v hv = Projectivization.mk F w hw →
    LinearMap.ker ℓ = LinearMap.ker m →
    (ℓ v = 0 ↔ m w = 0)

end Covectors

end JointGeometry.ProjectiveIncidenceSpec
