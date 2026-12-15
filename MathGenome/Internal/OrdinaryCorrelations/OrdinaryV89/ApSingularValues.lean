import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ApSingularValues
import Mathlib.Analysis.Matrix.Spectrum

namespace OrdinaryV89

open scoped Matrix

/-- The images of the positive singular directions, divided by their singular values,
are orthonormal. The zero singular directions are killed by the matrix. -/
theorem singularValues : Specs.OrdinaryV89.singularValuesStatement := by
  classical
  intro 𝕜 m n _ _ _ M
  let h := Matrix.isHermitian_conjTranspose_mul_self M
  let e := h.eigenvectorBasis
  let L := M.toEuclideanLin
  let σ : n → ℝ := fun j => ‖L (e j)‖
  have heig (j : n) :
      (Mᴴ * M).toEuclideanLin (e j) = (h.eigenvalues j : 𝕜) • e j := by
    apply WithLp.ofLp_injective
    simpa only [Matrix.toLpLin_apply, WithLp.ofLp_toLp, WithLp.ofLp_smul,
      RCLike.real_smul_eq_coe_smul (K := 𝕜)] using h.mulVec_eigenvectorBasis j
  have hinner (i j : n) :
      inner 𝕜 (L (e i)) (L (e j)) = inner 𝕜 (e i) ((Mᴴ * M).toEuclideanLin (e j)) := by
    rw [Matrix.toLpLin_mul_same, LinearMap.comp_apply,
      Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]
  refine ⟨e, σ, fun j => norm_nonneg _, ?_, ?_, ?_⟩
  · intro j
    have hσ : (σ j : 𝕜) ^ 2 = (h.eigenvalues j : 𝕜) := by
      calc
        (σ j : 𝕜) ^ 2 = inner 𝕜 (L (e j)) (L (e j)) :=
          (inner_self_eq_norm_sq_to_K _).symm
        _ = (h.eigenvalues j : 𝕜) := by
          rw [hinner, heig, inner_smul_right, inner_self_eq_norm_sq_to_K,
            e.orthonormal.norm_eq_one]
          simp
    rw [heig, hσ]
  · constructor
    · intro j
      have hj : 0 < σ j.val := j.property
      change ‖(((σ j.val)⁻¹ : ℝ) : 𝕜) • L (e j.val)‖ = 1
      rw [norm_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr hj)]
      change (σ j.val)⁻¹ * σ j.val = 1
      exact inv_mul_cancel₀ hj.ne'
    · intro i j hij
      have hne : i.val ≠ j.val := fun heq => hij (Subtype.ext heq)
      have hz : inner 𝕜 (L (e i.val)) (L (e j.val)) = 0 := by
        rw [hinner, heig, inner_smul_right, e.orthonormal.inner_eq_zero hne, mul_zero]
      change inner 𝕜 (M.toEuclideanLin (e i.val)) (M.toEuclideanLin (e j.val)) = 0 at hz
      simp only [inner_smul_left, inner_smul_right, hz, mul_zero]
  · intro j hj
    exact norm_eq_zero.mp (le_antisymm (le_of_not_gt hj) (norm_nonneg _))

end OrdinaryV89
