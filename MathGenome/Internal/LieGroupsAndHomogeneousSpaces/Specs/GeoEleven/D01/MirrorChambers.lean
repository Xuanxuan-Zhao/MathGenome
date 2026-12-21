import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Convex.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Topology.Connected.Basic

namespace GeoEleven.D01.MirrorChambers

variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The complement of the union of the kernels of the forms. -/
def regularSet (forms : ι → E →ₗ[ℝ] ℝ) : Set E :=
  {y | ∀ i, forms i y ≠ 0}

/-- The strict sign region of a regular base point. The product is positive
exactly when the two evaluations have the same strict sign. -/
def strictSignRegion (forms : ι → E →ₗ[ℝ] ℝ) (x : E) : Set E :=
  {y | ∀ i, 0 < forms i x * forms i y}

/-- The region defined by the corresponding weak inequalities. -/
def weakSignRegion (forms : ι → E →ₗ[ℝ] ℝ) (x : E) : Set E :=
  {y | ∀ i, 0 ≤ forms i x * forms i y}

namespace Specs

def component_eq_strictSignRegion : Prop :=
  ∀ {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Finite ι] [FiniteDimensional ℝ E] (forms : ι → E →ₗ[ℝ] ℝ), (∀ i, forms i ≠ 0) →
    ∀ x ∈ regularSet forms,
      connectedComponentIn (regularSet forms) x = strictSignRegion forms x

def isOpen_component : Prop :=
  ∀ {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Finite ι] [FiniteDimensional ℝ E] (forms : ι → E →ₗ[ℝ] ℝ), (∀ i, forms i ≠ 0) →
    ∀ x ∈ regularSet forms, IsOpen (connectedComponentIn (regularSet forms) x)

def convex_component : Prop :=
  ∀ {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Finite ι] [FiniteDimensional ℝ E] (forms : ι → E →ₗ[ℝ] ℝ), (∀ i, forms i ≠ 0) →
    ∀ x ∈ regularSet forms, Convex ℝ (connectedComponentIn (regularSet forms) x)

def pos_smul_mem_component : Prop :=
  ∀ {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Finite ι] [FiniteDimensional ℝ E] (forms : ι → E →ₗ[ℝ] ℝ), (∀ i, forms i ≠ 0) →
    ∀ x ∈ regularSet forms, ∀ y ∈ connectedComponentIn (regularSet forms) x,
      ∀ a : ℝ, 0 < a → a • y ∈ connectedComponentIn (regularSet forms) x

def closure_component_eq_weakSignRegion : Prop :=
  ∀ {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Finite ι] [FiniteDimensional ℝ E] (forms : ι → E →ₗ[ℝ] ℝ), (∀ i, forms i ≠ 0) →
    ∀ x ∈ regularSet forms,
      closure (connectedComponentIn (regularSet forms) x) = weakSignRegion forms x

def exists_mem_closure_component : Prop :=
  ∀ {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Finite ι] [FiniteDimensional ℝ E] (forms : ι → E →ₗ[ℝ] ℝ), (∀ i, forms i ≠ 0) →
    ∀ y : E, ∃ x ∈ regularSet forms, y ∈ closure (connectedComponentIn (regularSet forms) x)

end Specs
end GeoEleven.D01.MirrorChambers
