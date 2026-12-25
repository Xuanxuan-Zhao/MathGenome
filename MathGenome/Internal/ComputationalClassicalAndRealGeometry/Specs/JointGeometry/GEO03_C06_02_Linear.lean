import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-! The linear clauses of GEO03-C06-02. A hyperplane reflection is represented
by reflection in the orthogonal complement of a nonzero normal. -/

open Submodule

namespace JointGeometry.Specs.GEO03

/-- An orthogonal map is a product of at most the dimension many hyperplane reflections. -/
def LinearReflectionGeneration : Prop :=
  ∀ {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (R : V ≃ₗᵢ[ℝ] V),
    ∃ normals : List V, normals.length ≤ Module.finrank ℝ V ∧
      (∀ v ∈ normals, v ≠ 0) ∧ R = (normals.map fun v => (ℝ ∙ v)ᗮ.reflection).prod

/-- Each genuine hyperplane reflection has determinant `-1`. -/
def DetLinearHyperplaneReflection : Prop :=
  ∀ {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (v : V), v ≠ 0 →
    LinearMap.det ((ℝ ∙ v)ᗮ.reflection).toLinearMap = -1

/-- The determinant encodes the length parity of every reflection decomposition. -/
def DetLinearReflectionDecomposition : Prop :=
  ∀ {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (R : V ≃ₗᵢ[ℝ] V) (normals : List V),
    (∀ v ∈ normals, v ≠ 0) → R = (normals.map fun v => (ℝ ∙ v)ᗮ.reflection).prod →
    LinearMap.det R.toLinearMap = (-1 : ℝ) ^ normals.length

end JointGeometry.Specs.GEO03
