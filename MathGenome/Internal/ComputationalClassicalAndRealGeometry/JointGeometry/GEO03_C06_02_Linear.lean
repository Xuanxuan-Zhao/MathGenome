import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_C06_02_Linear

/-! Linear hyperplane reflection generation and determinant parity. -/

open Submodule

namespace JointGeometry.GEO03

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

private theorem reflection_top_eq_one :
    (⊤ : Submodule ℝ V).reflection = (1 : V ≃ₗᵢ[ℝ] V) := by
  ext x
  apply Submodule.reflection_mem_subspace_eq_self
  simp

variable [FiniteDimensional ℝ V]

/-- Every orthogonal map is a product of at most `finrank ℝ V` genuine
hyperplane reflections. -/
theorem linearReflectionGeneration (R : V ≃ₗᵢ[ℝ] V) :
    ∃ normals : List V, normals.length ≤ Module.finrank ℝ V ∧
      (∀ v ∈ normals, v ≠ 0) ∧ R = (normals.map fun v => (ℝ ∙ v)ᗮ.reflection).prod := by
  classical
  obtain ⟨normals, hlength, hR⟩ := R.reflections_generate_dim
  refine ⟨normals.filter (fun v => decide (v ≠ 0)), (List.length_filter_le _ _).trans hlength,
    fun v hv => of_decide_eq_true (List.mem_filter.mp hv).2, ?_⟩
  rw [hR]
  clear hR hlength R
  induction normals with
  | nil => rfl
  | cons v normals ih =>
    by_cases hv : v = 0
    · subst v
      simp [reflection_top_eq_one, ih]
    · simp [hv, ih]

/-- The reflection in the hyperplane perpendicular to a nonzero normal has determinant `-1`. -/
theorem det_linearHyperplaneReflection (v : V) (hv : v ≠ 0) :
    LinearMap.det ((ℝ ∙ v)ᗮ.reflection).toLinearMap = -1 := by
  rw [Submodule.det_reflection, Submodule.orthogonal_orthogonal,
    finrank_span_singleton hv, pow_one]

/-- Every decomposition into genuine hyperplane reflections has determinant
`(-1) ^ length`, which determines the parity of the length. -/
theorem det_linearReflectionDecomposition (R : V ≃ₗᵢ[ℝ] V) (normals : List V)
    (hnormals : ∀ v ∈ normals, v ≠ 0) (hR : R = (normals.map fun v => (ℝ ∙ v)ᗮ.reflection).prod) :
    LinearMap.det R.toLinearMap = (-1 : ℝ) ^ normals.length := by
  subst R
  induction normals with
  | nil =>
    change LinearMap.det (1 : V →ₗ[ℝ] V) = (-1 : ℝ) ^ 0
    simp
  | cons v normals ih =>
    have hv := hnormals v (List.mem_cons_self)
    have htail := ih (fun w hw => hnormals w (List.mem_cons_of_mem _ hw))
    rw [List.map_cons, List.prod_cons, List.length_cons, pow_succ']
    change LinearMap.det
      (((ℝ ∙ v)ᗮ.reflection).toLinearMap * ((normals.map fun w => (ℝ ∙ w)ᗮ.reflection).prod).toLinearMap) =
        -1 * (-1 : ℝ) ^ normals.length
    rw [map_mul, det_linearHyperplaneReflection v hv, htail]

end JointGeometry.GEO03
