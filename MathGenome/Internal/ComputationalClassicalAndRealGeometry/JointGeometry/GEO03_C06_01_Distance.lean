import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_C06_01_Distance

/-! Distance scaling in finite-dimensional Euclidean affine spaces. -/

namespace JointGeometry.GEO03

private theorem exists_linearIsometryEquiv_of_isometry
    {V W : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    (hdim : Module.finrank ℝ V = Module.finrank ℝ W)
    (g : V → W) (hg : Isometry g) (hg0 : g 0 = 0) :
    ∃ R : V ≃ₗᵢ[ℝ] W, ∀ x, g x = R x := by
  have hnorm (x : V) : ‖g x‖ = ‖x‖ := by
    simpa only [hg0, dist_zero_right] using hg.dist_eq x 0
  have hinner (x y : V) : inner ℝ (g x) (g y) = inner ℝ x y := by
    rw [real_inner_eq_norm_mul_self_add_norm_mul_self_sub_norm_sub_mul_self_div_two,
      real_inner_eq_norm_mul_self_add_norm_mul_self_sub_norm_sub_mul_self_div_two x y,
      hnorm x, hnorm y, ← dist_eq_norm, hg.dist_eq, dist_eq_norm]
  let e := stdOrthonormalBasis ℝ V
  have he : Orthonormal ℝ (fun i => g (e i)) := by
    rw [orthonormal_iff_ite]
    intro i j
    exact (hinner _ _).trans (orthonormal_iff_ite.mp e.orthonormal i j)
  have hspan : Submodule.span ℝ (Set.range (fun i => g (e i))) = ⊤ :=
    he.linearIndependent.span_eq_top_of_card_eq_finrank' (by simpa using hdim)
  let e' := OrthonormalBasis.mk he hspan.ge
  have he' (i) : e' i = g (e i) := congrFun (OrthonormalBasis.coe_mk he hspan.ge) i
  refine ⟨e.repr.trans e'.repr.symm, fun x => e'.repr.injective ?_⟩
  rw [LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.apply_symm_apply]
  ext i
  rw [e'.repr_apply_apply, e.repr_apply_apply, he', hinner]

/-- At any origin a positive distance scale comes from scaling a linear isometric equivalence. -/
theorem distanceScaling_iff : Specs.GEO03.DistanceScalingIff := by
  intro V W P Q _ _ _ _ _ _ _ _ _ _ n hn hV hW f s hs o
  constructor
  · intro hf
    let g : V → W := fun x => s⁻¹ • (f (x +ᵥ o) -ᵥ f o)
    have hg0 : g 0 = 0 := by simp [g]
    have hg : Isometry g := by
      apply Isometry.of_dist_eq
      intro x y
      unfold g
      rw [dist_eq_norm, ← smul_sub, vsub_sub_vsub_cancel_right,
        norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs),
        ← dist_eq_norm_vsub W, hf, ← mul_assoc, inv_mul_cancel₀ hs.ne', one_mul,
        dist_eq_norm_vsub V, vadd_vsub_vadd_cancel_right, ← dist_eq_norm]
    obtain ⟨R, hR⟩ := exists_linearIsometryEquiv_of_isometry (hV.trans hW.symm) g hg hg0
    refine ⟨R, fun x => ?_⟩
    rw [← hR]
    simp [g, smul_smul, mul_inv_cancel₀ hs.ne']
  · rintro ⟨R, hR⟩ x y
    rw [dist_eq_norm_vsub W, dist_eq_norm_vsub V, hR x, hR y,
      vadd_vsub_vadd_cancel_right, ← smul_sub, ← map_sub, vsub_sub_vsub_cancel_right,
      norm_smul, Real.norm_eq_abs, abs_of_pos hs, R.norm_map]

/-- The formula and its converse in arbitrary orthonormal affine coordinates. -/
theorem distanceScaling_iff_inCoordinates : Specs.GEO03.DistanceScalingIffInCoordinates := by
  intro V W P Q _ _ _ _ _ _ _ _ _ _ n hn e e' o o' f s hs
  have hV : Module.finrank ℝ V = n := by simpa using Module.finrank_eq_card_basis e.toBasis
  have hW : Module.finrank ℝ W = n := by simpa using Module.finrank_eq_card_basis e'.toBasis
  rw [distanceScaling_iff hn hV hW f s hs o]
  constructor
  · rintro ⟨R, hR⟩
    let C := e.repr.symm.trans (R.trans e'.repr)
    refine ⟨C, e'.repr (f o -ᵥ o'), fun x => ?_⟩
    rw [hR x, vadd_vsub_assoc, map_add, map_smul]
    simp [C]
  · rintro ⟨C, b, hC⟩
    have hb : e'.repr (f o -ᵥ o') = b := by simpa using hC o
    let R := e.repr.trans (C.trans e'.repr.symm)
    refine ⟨R, fun x => ?_⟩
    apply (Equiv.vaddConst (f o)).symm.injective
    apply e'.repr.injective
    change e'.repr (f x -ᵥ f o) = e'.repr (((s • R (x -ᵥ o)) +ᵥ f o) -ᵥ f o)
    rw [vadd_vsub, map_smul, ← vsub_sub_vsub_cancel_right (f x) (f o) o',
      map_sub, hC x, hb, add_sub_cancel_right]
    simp [R]

theorem bijective_of_distanceScaling : Specs.GEO03.BijectiveOfDistanceScaling := by
  intro V W P Q _ _ _ _ _ _ _ _ _ _ n hn hV hW f s hs hf
  let o : P := Classical.choice inferInstance
  obtain ⟨R, hR⟩ := (distanceScaling_iff hn hV hW f s hs o).mp hf
  constructor
  · intro x y hxy
    apply dist_eq_zero.mp
    have h := hf x y
    rw [hxy, dist_self] at h
    exact (mul_eq_zero.mp h.symm).resolve_left hs.ne'
  · intro y
    refine ⟨(R.symm (s⁻¹ • (y -ᵥ f o))) +ᵥ o, ?_⟩
    rw [hR]
    simp [smul_smul, mul_inv_cancel₀ hs.ne']

theorem isometry_iff_scale_eq_one : Specs.GEO03.IsometryIffScaleEqOne := by
  intro V W P Q _ _ _ _ _ _ _ _ _ _ n hn hV hW f s hs hf
  constructor
  · intro h
    obtain ⟨u, hu⟩ := (Module.finrank_pos_iff_exists_ne_zero (R := ℝ) (M := V)).mp
      (hV.symm ▸ hn)
    let o : P := Classical.choice inferInstance
    have hd : 0 < dist (u +ᵥ o) o := by
      rw [dist_eq_norm_vsub V, vadd_vsub]
      exact norm_pos_iff.mpr hu
    apply mul_right_cancel₀ hd.ne'
    rw [one_mul, ← hf, h.dist_eq]
  · rintro rfl
    exact Isometry.of_dist_eq (fun x y => by simpa only [one_mul] using hf x y)

end JointGeometry.GEO03
