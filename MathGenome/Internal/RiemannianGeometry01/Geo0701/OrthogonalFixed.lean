import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.OrthogonalFixed
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Normed.Module.RCLike.Basic

namespace Geo0701

/-- An orthogonal automorphism whose determinant differs from that of minus the identity
has a unit fixed vector. -/
theorem exists_unit_fixed_of_det
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (P : E ≃ₗᵢ[ℝ] E)
    (hP : LinearMap.det P.toLinearMap = -((-1 : ℝ) ^ Module.finrank ℝ E)) :
    ∃ v : E, ‖v‖ = 1 ∧ P v = v := by
  let D : E →ₗ[ℝ] E := LinearMap.id - P.toLinearMap
  have hfactor : D = ((-1 : ℝ) • P.toLinearMap).comp D.adjoint := by
    have hadjoint : D.adjoint = LinearMap.id - P.symm.toLinearMap := by
      simp [D, P.adjoint_toLinearMap_eq_symm]
    rw [hadjoint]
    apply LinearMap.ext
    intro x
    simp [D, map_sub, neg_sub]
  have hdet_adjoint : D.adjoint.det = D.det := by
    let b := stdOrthonormalBasis ℝ E
    rw [← LinearMap.det_toMatrix b.toBasis D.adjoint, LinearMap.toMatrix_adjoint b b,
      Matrix.det_conjTranspose, star_trivial, LinearMap.det_toMatrix]
  have hdet_neg : (((-1 : ℝ) • P.toLinearMap) : E →ₗ[ℝ] E).det = -1 := by
    rw [LinearMap.det_smul, hP, mul_neg, ← mul_pow]
    simp
  have hdet_eq : D.det = -D.det := calc
    D.det = LinearMap.det (((-1 : ℝ) • P.toLinearMap).comp D.adjoint) :=
      congrArg LinearMap.det hfactor
    _ = -D.det := by rw [LinearMap.det_comp, hdet_neg, hdet_adjoint, neg_one_mul]
  have hdet_zero : D.det = 0 := add_self_eq_zero.mp (eq_neg_iff_add_eq_zero.mp hdet_eq)
  obtain ⟨w, hw, hw_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.det_eq_zero_iff_ker_ne_bot.mp hdet_zero)
  have hw_fixed : P w = w := by
    have hzero : D w = 0 := LinearMap.mem_ker.mp hw
    exact (sub_eq_zero.mp (show w - P w = 0 from hzero)).symm
  exact ⟨(‖w‖⁻¹ : ℝ) • w, norm_smul_inv_norm hw_ne, by rw [map_smul, hw_fixed]⟩

end Geo0701
