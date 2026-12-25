import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_C06_01
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_C06_01_Distance

/-! Distance preservation and Euclidean similarities. -/

namespace JointGeometry.GEO03

private theorem norm_scaling_of_angle_preserving
    {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (L : V ≃ₗ[ℝ] W) (e : V) (he : ‖e‖ = 1)
    (hangle : ∀ u v : V, InnerProductGeometry.angle (L u) (L v) =
      InnerProductGeometry.angle u v) :
    ∀ u : V, ‖L u‖ = ‖L e‖ * ‖u‖ := by
  have equal_image_norms (u v : V) (h : ‖u‖ = ‖v‖) : ‖L u‖ = ‖L v‖ := by
    have hperp := (real_inner_add_sub_eq_zero_iff u v).2 h
    have hright := (InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two
      (u + v) (u - v)).1 hperp
    rw [← hangle, map_add, map_sub] at hright
    exact (real_inner_add_sub_eq_zero_iff (L u) (L v)).1
      ((InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two _ _).2 hright)
  intro u
  by_cases hu : u = 0
  · simp [hu]
  have hpos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hnorm : ‖‖u‖ • e‖ = ‖u‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hpos, he, mul_one]
  calc
    ‖L u‖ = ‖L (‖u‖ • e)‖ := equal_image_norms _ _ hnorm.symm
    _ = ‖L e‖ * ‖u‖ := by
      rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hpos, mul_comm]

theorem angle_preserving_iff_similarity : Specs.GEO03.AnglePreservingIffSimilarity := by
  intro V W P Q _ _ _ _ _ _ _ _ _ _ n hn hV hW f
  constructor
  · intro h
    let o : P := Classical.choice inferInstance
    have hangle (u v : V) : InnerProductGeometry.angle (f.linear u) (f.linear v) =
        InnerProductGeometry.angle u v := by
      by_cases hu : u = 0
      · simp [hu, InnerProductGeometry.angle_zero_left]
      by_cases hv : v = 0
      · simp [hv, InnerProductGeometry.angle_zero_right]
      have h' := h (u +ᵥ o) o (v +ᵥ o)
        (vsub_ne_zero.mp (by simpa only [vadd_vsub] using hu))
        (vsub_ne_zero.mp (by simpa only [vadd_vsub] using hv))
      simpa only [EuclideanGeometry.angle, f.map_vadd, vadd_vsub] using h'
    let e := stdOrthonormalBasis ℝ V ⟨0, hV.symm ▸ hn⟩
    have he : ‖e‖ = 1 := (stdOrthonormalBasis ℝ V).orthonormal.norm_eq_one _
    have hne : e ≠ 0 := by
      intro he0
      simp [he0] at he
    refine ⟨‖f.linear e‖, norm_pos_iff.mpr (f.linear.map_ne_zero_iff.mpr hne), ?_⟩
    intro x y
    have hxy : f.linear (x -ᵥ y) = f x -ᵥ f y := f.toAffineMap.linear_apply_vsub x y
    rw [dist_eq_norm_vsub W, dist_eq_norm_vsub V, ← hxy]
    exact norm_scaling_of_angle_preserving f.linear e he hangle (x -ᵥ y)
  · rintro ⟨s, hs, hf⟩ x y z _ _
    obtain ⟨R, hR⟩ := (distanceScaling_iff hn hV hW (fun p => f p) s hs y).mp hf
    simp only [EuclideanGeometry.angle, hR x, hR z, vadd_vsub]
    rw [InnerProductGeometry.angle_smul_smul hs.ne']
    exact R.toLinearIsometry.angle_map _ _

universe u₁ u₂ u₃ u₄

theorem euclidean_similarities : Specs.GEO03.EuclideanSimilarities.{u₁, u₂, u₃, u₄} :=
  ⟨distanceScaling_iff, distanceScaling_iff_inCoordinates, bijective_of_distanceScaling,
    isometry_iff_scale_eq_one, angle_preserving_iff_similarity⟩

end JointGeometry.GEO03
