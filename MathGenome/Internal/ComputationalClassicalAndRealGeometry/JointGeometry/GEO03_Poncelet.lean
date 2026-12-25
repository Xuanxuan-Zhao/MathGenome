import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_RealConics
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_Poncelet
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Real.Sqrt

namespace JointGeometry.GEO03.Poncelet

open scoped RealInnerProductSpace
open Set

local notation "E₂" => EuclideanSpace ℝ (Fin 2)

abbrev boundary := @Specs.GEO03.Poncelet.boundary
abbrev filled := @Specs.GEO03.Poncelet.filled
abbrev inside := @Specs.GEO03.Poncelet.inside
abbrev Positive := @Specs.GEO03.Poncelet.Positive
abbrev sideDet := @Specs.GEO03.Poncelet.sideDet
abbrev tangentLine := @Specs.GEO03.Poncelet.tangentLine
abbrev TangentChord := @Specs.GEO03.Poncelet.TangentChord
abbrev StrictlyNested := @Specs.GEO03.Poncelet.StrictlyNested
abbrev LeftStep := @Specs.GEO03.Poncelet.LeftStep
abbrev RightStep := @Specs.GEO03.Poncelet.RightStep

theorem tangentLine_support : Specs.GEO03.Poncelet.TangentLineSupport := by
  intro V P _ _ _ f u hu
  have hu' : ‖u‖ = 1 := by simpa [dist_zero_right] using hu
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    change dist (f.symm x) 0 ≤ 1 at hx
    rw [dist_zero_right] at hx
    have hinner : ⟪u, f.symm x⟫ ≤ ‖f.symm x‖ := by
      simpa [hu'] using real_inner_le_norm u (f.symm x)
    exact hinner.trans hx
  · intro x hx
    change dist (f.symm x) 0 < 1 at hx
    rw [dist_zero_right] at hx
    have hinner : ⟪u, f.symm x⟫ ≤ ‖f.symm x‖ := by
      simpa [hu'] using real_inner_le_norm u (f.symm x)
    exact hinner.trans_lt hx
  · ext x
    constructor
    · rintro ⟨hx, hfill⟩
      have hx' : ⟪u, f.symm x⟫ = 1 := hx
      change dist (f.symm x) 0 ≤ 1 at hfill
      rw [dist_zero_right] at hfill
      have hsq := (sq_le_sq₀ (norm_nonneg (f.symm x)) zero_le_one).2 hfill
      have hn := norm_sub_sq_real u (f.symm x)
      rw [hu', hx'] at hn
      have hz : ‖u - f.symm x‖ = 0 := le_antisymm (by nlinarith) (norm_nonneg _)
      obtain heq := sub_eq_zero.mp (norm_eq_zero.mp hz)
      exact Set.mem_singleton_iff.mpr (by rw [heq, f.apply_symm_apply])
    · rintro rfl
      constructor
      · change ⟪u, f.symm (f u)⟫ = 1
        rw [f.symm_apply_apply, real_inner_self_eq_norm_sq, hu']
        norm_num
      · change dist (f.symm (f u)) 0 ≤ 1
        simp [dist_zero_right, hu']

private theorem norm_sq_coords (x : E₂) : ‖x‖ ^ 2 = (x 0)^2 + (x 1)^2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

private theorem regions_of_norm_sq
    {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MetricSpace P] [NormedAddTorsor V P] (f : E₂ ≃ᵃ[ℝ] P)
    (e : P ≃ᵃⁱ[ℝ] E₂) (a b : ℝ)
    (h : ∀ x, ‖f.symm x‖ ^ 2 = (e x 0)^2 / a^2 + (e x 1)^2 / b^2) :
    boundary f = ellipseBoundary e a b ∧ filled f = filledEllipse e a b ∧
      inside f = ellipseInterior e a b := by
  refine ⟨?_, ?_, ?_⟩
  · ext x
    change dist (f.symm x) 0 = 1 ↔ (e x 0)^2 / a^2 + (e x 1)^2 / b^2 = 1
    rw [dist_zero_right, ← h]
    simpa only [one_pow] using (sq_eq_sq₀ (norm_nonneg (f.symm x)) zero_le_one).symm
  · ext x
    change dist (f.symm x) 0 ≤ 1 ↔ (e x 0)^2 / a^2 + (e x 1)^2 / b^2 ≤ 1
    rw [dist_zero_right, ← h]
    simpa only [one_pow] using (sq_le_sq₀ (norm_nonneg (f.symm x)) zero_le_one).symm
  · ext x
    change dist (f.symm x) 0 < 1 ↔ (e x 0)^2 / a^2 + (e x 1)^2 / b^2 < 1
    rw [dist_zero_right, ← h]
    simpa only [one_pow] using (sq_lt_sq₀ (norm_nonneg (f.symm x)) zero_le_one).symm

private noncomputable def scaleCoords (s : Fin 2 → ℝ) (hs : ∀ i, s i ≠ 0) :
    E₂ ≃ₗ[ℝ] E₂ :=
  let coords := WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)
  coords.trans ((LinearEquiv.piCongrRight fun i =>
    LinearEquiv.smulOfNeZero ℝ ℝ (s i) (hs i)).trans coords.symm)

private theorem scaleCoords_apply (s : Fin 2 → ℝ) (hs : ∀ i, s i ≠ 0) (x : E₂) (i : Fin 2) :
    scaleCoords s hs x i = s i * x i := rfl

private theorem scaleCoords_symm_apply (s : Fin 2 → ℝ) (hs : ∀ i, s i ≠ 0) (x : E₂)
    (i : Fin 2) : (scaleCoords s hs).symm x i = x i / s i := by
  have h := congrArg (fun y : E₂ => y i)
    ((scaleCoords s hs).apply_symm_apply x)
  rw [scaleCoords_apply] at h
  exact (eq_div_iff (hs i)).2 (by simpa [mul_comm] using h)

private theorem det_scaleCoords (s : Fin 2 → ℝ) (hs : ∀ i, s i ≠ 0) :
    LinearMap.det (scaleCoords s hs).toLinearMap = s 0 * s 1 := by
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  rw [← LinearMap.det_toMatrix b.toBasis, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, b, EuclideanSpace.basisFun_toBasis, scaleCoords_apply]

theorem ellipse_to_positiveChart : Specs.GEO03.Poncelet.EllipseToPositiveChart := by
  intro V P _ _ _ _ o e a b hb hab
  have ha := hb.trans_le hab
  let d := LinearMap.det (e.toAffineEquiv.symm.trans o).linear.toLinearMap
  have hd : d ≠ 0 := by
    simpa [d] using Units.ne_zero (LinearEquiv.det (e.toAffineEquiv.symm.trans o).linear)
  let a' := if 0 < d then a else -a
  have ha' : a' ≠ 0 := by dsimp [a']; split <;> simp [ha.ne']
  have hs : ∀ i : Fin 2, (if i = 0 then a' else b) ≠ 0 := by
    intro i
    split
    · exact ha'
    · exact hb.ne'
  let D := scaleCoords (fun i => if i = 0 then a' else b) hs
  let f := D.toAffineEquiv.trans e.toAffineEquiv.symm
  have hdet : LinearMap.det D.toLinearMap = a' * b := by
    simpa [D] using det_scaleCoords _ hs
  refine ⟨f, ?_, ?_⟩
  · change 0 < LinearMap.det ((f.trans o).linear.toLinearMap)
    change 0 < LinearMap.det
      (((e.toAffineEquiv.symm.trans o).linear.toLinearMap).comp D.toLinearMap)
    rw [LinearMap.det_comp, hdet]
    change 0 < d * (a' * b)
    by_cases h : 0 < d
    · simpa [a', h] using mul_pos h (mul_pos ha hb)
    · have hd' : d < 0 := lt_of_le_of_ne (le_of_not_gt h) hd
      simpa [a', h] using mul_pos_of_neg_of_neg hd' (mul_neg_of_neg_of_pos (neg_neg_of_pos ha) hb)
  · apply regions_of_norm_sq
    intro x
    change ‖D.symm (e x)‖ ^ 2 = _
    rw [norm_sq_coords, scaleCoords_symm_apply, scaleCoords_symm_apply]
    simp [show (1 : Fin 2) ≠ 0 by decide, div_pow]
    have : a'^2 = a^2 := by dsimp [a']; split <;> ring
    rw [this]

/-- In orthonormal coordinates, the inverse chart's squared norm is a positive
diagonal quadratic form centered at the image of the origin. -/
theorem chart_to_ellipse : Specs.GEO03.Poncelet.ChartToEllipse := by
  intro V P _ _ _ _ f
  let L := f.symm.linear.toLinearMap
  have : FiniteDimensional ℝ V := FiniteDimensional.of_injective L f.symm.linear.injective
  have hdim : Module.finrank ℝ V = 2 :=
    f.symm.linear.finrank_eq.trans finrank_euclideanSpace_fin
  let T := L.adjoint.comp L
  have hT : T.IsSymmetric := LinearMap.isSymmetric_adjoint_comp_self L
  let B := hT.eigenvectorBasis hdim
  let eigenvalue := hT.eigenvalues hdim
  have hform (v : V) : ‖L v‖ ^ 2 = ⟪v, T v⟫ := by
    rw [← real_inner_self_eq_norm_sq]
    exact (L.adjoint_inner_right v (L v)).symm
  have heigen_pos (i : Fin 2) : 0 < eigenvalue i := by
    have h := hform (B i)
    change ‖L (B i)‖ ^ 2 = ⟪B i, T (hT.eigenvectorBasis hdim i)⟫ at h
    rw [hT.apply_eigenvectorBasis, inner_smul_right, real_inner_self_eq_norm_sq,
      B.norm_eq_one] at h
    have hv : L (B i) ≠ 0 := by
      intro hz
      exact B.toBasis.ne_zero i (f.symm.linear.injective (hz.trans L.map_zero.symm))
    have h' : ‖L (B i)‖ ^ 2 = eigenvalue i := by simpa [eigenvalue] using h
    rw [← h']
    exact pow_pos (norm_pos_iff.mpr hv) _
  have horder : eigenvalue 1 ≤ eigenvalue 0 := hT.eigenvalues_antitone hdim (by decide)
  let a := (Real.sqrt (eigenvalue 1))⁻¹
  let b := (Real.sqrt (eigenvalue 0))⁻¹
  have ha : 0 < Real.sqrt (eigenvalue 1) := Real.sqrt_pos.2 (heigen_pos 1)
  have hb : 0 < Real.sqrt (eigenvalue 0) := Real.sqrt_pos.2 (heigen_pos 0)
  let B' := B.reindex (Equiv.swap (0 : Fin 2) 1)
  let e := (AffineIsometryEquiv.vaddConst ℝ (f 0)).symm.trans B'.repr.toAffineIsometryEquiv
  refine ⟨e, a, b, inv_pos.mpr hb, (inv_le_inv₀ hb ha).2 (Real.sqrt_le_sqrt horder), ?_⟩
  apply regions_of_norm_sq
  intro x
  let v : V := x -ᵥ f 0
  have hv : L v = f.symm x := by
    have h := f.symm.toAffineMap.linear_apply_vsub x (f 0)
    simpa [L, v, vsub_eq_sub] using h
  have he0 : e x 0 = B.repr v 1 := by
    change B'.repr v 0 = B.repr v 1
    rw [OrthonormalBasis.repr_reindex]
    simp
  have he1 : e x 1 = B.repr v 0 := by
    change B'.repr v 1 = B.repr v 0
    rw [OrthonormalBasis.repr_reindex]
    simp
  have hdiag (i : Fin 2) : B.repr (T v) i = eigenvalue i * B.repr v i :=
    hT.eigenvectorBasis_apply_self_apply hdim v i
  rw [← hv, hform, ← B.repr.inner_map_map, PiLp.inner_apply, Fin.sum_univ_two,
    hdiag, hdiag, he0, he1]
  simp [a, b, inv_pow, div_inv_eq_mul, Real.sq_sqrt (heigen_pos 0).le,
    Real.sq_sqrt (heigen_pos 1).le, RCLike.inner_apply]
  ring

end JointGeometry.GEO03.Poncelet
