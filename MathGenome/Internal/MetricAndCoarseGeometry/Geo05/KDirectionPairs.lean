import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.KDirectionPairs
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

namespace Geo05.KDirectionPairs

open Submodule

/-- The ordered unit pairs of a given inner product form one orthogonal orbit. -/
theorem directionPairCongruence (u v u' v' : EuclideanSpace ℝ (Fin 2))
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hu' : ‖u'‖ = 1) (hv' : ‖v'‖ = 1)
    (h : inner ℝ u v = inner ℝ u' v') :
    ∃ e : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2),
      e u = u' ∧ e v = v' := by
  let first := (ℝ ∙ (u - u'))ᗮ.reflection
  have hfirst : first u = u' := reflection_sub (hu.trans hu'.symm)
  let K := (ℝ ∙ (first v - v'))ᗮ
  have hinner : inner ℝ u' (first v) = inner ℝ u' v' := by
    rw [← hfirst, first.inner_map_map, h, hfirst]
  have huK : u' ∈ K := by
    change u' ∈ (ℝ ∙ (first v - v'))ᗮ
    rw [mem_orthogonal_singleton_iff_inner_left, inner_sub_right, hinner, sub_self]
  have hsecond : K.reflection (first v) = v' :=
    reflection_sub ((first.norm_map v).trans (hv.trans hv'.symm))
  exact ⟨first.trans K.reflection,
    by simpa only [LinearIsometryEquiv.trans_apply, hfirst] using
      K.reflection_mem_subspace_eq_self huK,
    hsecond⟩

/-- Every angle in the full unoriented range occurs between two unit directions. -/
theorem unitVectorsWithAngle (θ : ℝ) (hθ₀ : 0 ≤ θ) (hθπ : θ ≤ Real.pi) :
    ∃ u v : EuclideanSpace ℝ (Fin 2),
      ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ InnerProductGeometry.angle u v = θ := by
  let u : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
  let v : EuclideanSpace ℝ (Fin 2) := !₂[Real.cos θ, Real.sin θ]
  have hu : ‖u‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    change (1 : ℝ) ^ 2 + 0 ^ 2 = 1 ^ 2
    simp
  have hv : ‖v‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    change Real.cos θ ^ 2 + Real.sin θ ^ 2 = (1 : ℝ) ^ 2
    simpa only [add_comm, one_pow] using Real.sin_sq_add_cos_sq θ
  have huv : inner ℝ u v = Real.cos θ := by
    rw [PiLp.inner_apply, Fin.sum_univ_two, Real.inner_apply, Real.inner_apply]
    change (1 : ℝ) * Real.cos θ + 0 * Real.sin θ = Real.cos θ
    simp
  refine ⟨u, v, hu, hv, ?_⟩
  rw [InnerProductGeometry.angle, hu, hv, mul_one, div_one, huv,
    Real.arccos_cos hθ₀ hθπ]

end Geo05.KDirectionPairs
