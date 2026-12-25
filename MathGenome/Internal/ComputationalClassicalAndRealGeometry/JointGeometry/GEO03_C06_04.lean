import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_CircleImage
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_C06_02_Linear
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_C06_04

/-! Circle inversion, distance and tangent angles (GEO03-C06-04). -/

namespace JointGeometry.GEO03

open EuclideanGeometry Submodule InnerProductGeometry

theorem circleInversionOnExtendedPlane : Specs.GEO03.CircleInversionOnExtendedPlane := by
  intro V P _ _ _ _ _ O ρ hρ
  have hi := extendedInversion_involutive O ρ hρ
  refine ⟨hi, extendedInversion_none O hρ, extendedInversion_center O hρ,
    fun x hx => extendedInversion_some_of_ne hρ hx, ?_,
    extendedInversion_circle_through_center O ρ hρ,
    extendedInversion_line_avoiding_center O ρ hρ,
    extendedInversion_line_through_center O ρ hρ⟩
  intro C
  change IsGeneralizedCircle (extendedInversion O ρ hρ '' C) ↔ IsGeneralizedCircle C
  constructor
  · intro hC
    have h := extendedInversion_image_isGeneralizedCircle O ρ hρ _ hC
    exact (congrArg IsGeneralizedCircle (hi.leftInverse.image_image C)).mp h
  · exact extendedInversion_image_isGeneralizedCircle O ρ hρ C

theorem circleInversionDistance : Specs.GEO03.CircleInversionDistance := by
  intro V P _ _ _ _ _ O ρ _ x y hx hy
  rw [dist_inversion_inversion hx hy, div_mul_eq_mul_div]

theorem circleInversionDifferential : Specs.GEO03.CircleInversionDifferential := by
  intro V P _ _ _ _ hdim o O ρ hρ x hx
  let z : V := x -ᵥ O
  let s : ℝ := ρ ^ 2 / ‖z‖ ^ 2
  let R : V ≃ₗᵢ[ℝ] V := (ℝ ∙ z)ᗮ.reflection
  have hz : z ≠ 0 := vsub_ne_zero.mpr hx
  have hs : 0 < s := div_pos (sq_pos_of_pos hρ) (sq_pos_of_pos (norm_pos_iff.mpr hz))
  refine ⟨hs, ?_, ?_⟩
  · have hchart : (fun v : V => inversion O ρ (v +ᵥ O) -ᵥ O) = inversion (0 : V) ρ := by
      funext v
      rw [inversion_vsub_center, dist_eq_norm_vsub V, vadd_vsub]
      simp [inversion, dist_zero_right]
    rw [hchart]
    simpa only [dist_zero_right, sub_zero, div_pow] using
      (hasFDerivAt_inversion (R := ρ) hz)
  · have : FiniteDimensional ℝ V :=
      FiniteDimensional.of_finrank_pos (by rw [hdim.out]; decide)
    have hdet : LinearMap.det R.toLinearMap < 0 := by
      change LinearMap.det ((ℝ ∙ z)ᗮ.reflection).toLinearMap < 0
      rw [det_linearHyperplaneReflection z hz]
      exact neg_lt_zero.mpr zero_lt_one
    have ho : Orientation.map (Fin 2) R.toLinearEquiv o = -o :=
      (o.map_eq_neg_iff_det_neg R.toLinearEquiv (by simp [hdim.out])).mpr hdet
    intro u v hu hv
    change s • R u ≠ 0 ∧ s • R v ≠ 0 ∧
      InnerProductGeometry.angle (s • R u) (s • R v) = InnerProductGeometry.angle u v ∧
      o.oangle (s • R u) (s • R v) = -o.oangle u v
    refine ⟨smul_ne_zero hs.ne' (fun h => hu (R.map_eq_zero_iff.mp h)),
      smul_ne_zero hs.ne' (fun h => hv (R.map_eq_zero_iff.mp h)), ?_, ?_⟩
    · rw [angle_smul_left_of_pos _ _ hs, angle_smul_right_of_pos _ _ hs]
      exact R.toLinearIsometry.angle_map u v
    · rw [o.oangle_smul_left_of_pos _ _ hs, o.oangle_smul_right_of_pos _ _ hs]
      have hmap := o.oangle_map (R u) (R v) R
      have hneg : -o.oangle (R u) (R v) = o.oangle u v := by
        simpa only [ho, o.oangle_neg_orientation_eq_neg, LinearIsometryEquiv.symm_apply_apply]
          using hmap
      exact neg_eq_iff_eq_neg.mp hneg

end JointGeometry.GEO03
