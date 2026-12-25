import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_SpaceForms
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_SphericalTriangle

/-! The spherical triangle data used by the trigonometry and polar triangle laws. -/
set_option autoImplicit false

noncomputable section

namespace JointGeometry.SphericalTriangle

open P202.SpaceFormData (E)
open JointGeometry.SpaceForms (sphereDot sphereTangentPlane)
open JointGeometry.SphericalTriangleSpecs (dualNormal dualNormal_dot)

abbrev Triangle := SphericalTriangleSpecs.Triangle

abbrev region := SphericalTriangleSpecs.region
abbrev interior := SphericalTriangleSpecs.interior
abbrev side := SphericalTriangleSpecs.side
abbrev sideLength := SphericalTriangleSpecs.sideLength
abbrev sideProjection := SphericalTriangleSpecs.sideProjection
abbrev sideTangent := SphericalTriangleSpecs.sideTangent
abbrev angle := SphericalTriangleSpecs.angle
abbrev polarVertex := SphericalTriangleSpecs.polarVertex
abbrev IsInwardNormal := SphericalTriangleSpecs.IsInwardNormal

private theorem sideProjection_ne_zero (T : Triangle) (i j : Fin 3) (hij : i ≠ j) :
    sideProjection T i j ≠ 0 := by
  intro h
  have heq : (T.vertex j).val =
      sphereDot (n := 2) (T.vertex i).val (T.vertex j).val • (T.vertex i).val :=
    sub_eq_zero.mp h
  have hdot := congrArg (sphereDot (n := 2) (dualNormal T j)) heq
  have hpairing :
      sphereDot (n := 2) (dualNormal T j) (T.vertex j).val =
        sphereDot (n := 2) (T.vertex i).val (T.vertex j).val *
          sphereDot (n := 2) (dualNormal T j) (T.vertex i).val :=
    hdot.trans (real_inner_smul_right _ _ _)
  simp [dualNormal_dot, Ne.symm hij] at hpairing

theorem sideTangent_unit (T : Triangle) (i j : Fin 3) (hij : i ≠ j) :
    sideTangent T i j ∈ sphereTangentPlane (T.vertex i) ∧ ‖sideTangent T i j‖ = 1 := by
  have hp : ‖(T.vertex i).val‖ = 1 := mem_sphere_zero_iff_norm.mp (T.vertex i).property
  have hperp : inner ℝ (T.vertex i).val (sideProjection T i j) = 0 := by
    change inner ℝ (T.vertex i).val ((T.vertex j).val -
      inner ℝ (T.vertex i).val (T.vertex j).val • (T.vertex i).val) = 0
    rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hp]
    simp
  constructor
  · change inner ℝ (T.vertex i).val (‖sideProjection T i j‖⁻¹ • sideProjection T i j) = 0
    rw [real_inner_smul_right, hperp, mul_zero]
  · change ‖‖sideProjection T i j‖⁻¹ • sideProjection T i j‖ = 1
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (sideProjection_ne_zero T i j hij))]

theorem polarVertex_isInwardNormal (T : Triangle) (i : Fin 3) :
    IsInwardNormal T i (polarVertex T i) := by
  have hpairing (j : Fin 3) :
      sphereDot (n := 2) (polarVertex T i).val (T.vertex j).val =
        ‖dualNormal T i‖⁻¹ * (if i = j then 1 else 0) := by
    change inner ℝ (‖dualNormal T i‖⁻¹ • dualNormal T i) (T.vertex j).val = _
    rw [real_inner_smul_left]
    exact congrArg (fun r : ℝ => ‖dualNormal T i‖⁻¹ * r) (dualNormal_dot T i j)
  have hn : dualNormal T i ≠ 0 := by
    intro h
    simpa [h, sphereDot, SpaceFormSpecs.sphereDot] using dualNormal_dot T i i
  constructor
  · change 0 < sphereDot (n := 2) (polarVertex T i).val (T.vertex i).val
    simpa [hpairing] using inv_pos.mpr (norm_pos_iff.mpr hn)
  · intro j hji
    change sphereDot (n := 2) (polarVertex T i).val (T.vertex j).val = 0
    simp [hpairing, Ne.symm hji]

end JointGeometry.SphericalTriangle
