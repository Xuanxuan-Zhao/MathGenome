import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GPolarFunctional
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GBodyPolar
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GSurfacePolar
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.C04_01
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

noncomputable section
open MeasureTheory Set Metric Filter
open scoped RealInnerProductSpace Topology
namespace A056.Geometry

abbrev GPolarFunctional.polarVolume {n : ℕ} (K : Set (E n)) (z : E n) : ℝ :=
  A056.Geometry.polarVolume K z

variable {n : ℕ} [NeZero n]

private abbrev pol (K : ConvexBody (E n)) (z : E n) :=
  diamondPolar ((fun x => x - z) '' (K : Set (E n)))

private def gap (K : ConvexBody (E n)) (z : E n) (u : UnitSphere n) :=
  bodySupport K u.val - ⟪u.val,z⟫

variable (K : ConvexBody (E n)) {z : E n}

private lemma pol_compact (hz : z ∈ interior (K : Set (E n))) : IsCompact (pol K z) := by
  have hc := K.isCompact.image (continuous_id.sub (continuous_const (y := z)))
  have hv : Convex ℝ ((fun x => x - z) '' (K : Set (E n))) := by
    simpa only [sub_eq_add_neg, add_comm] using K.convex.translate (-z)
  have hi : (0 : E n) ∈ interior ((fun x => x - z) '' (K : Set (E n))) := by
    rw [mem_interior_iff_mem_nhds]
    have h := (continuous_id.add (continuous_const (y := z))).continuousAt (x := (0 : E n))
    apply mem_of_superset (h.preimage_mem_nhds (show (K : Set (E n)) ∈ 𝓝 (id 0 + z) by
      simpa using mem_interior_iff_mem_nhds.mp hz))
    exact fun x hx => ⟨x+z, hx, add_sub_cancel_right _ _⟩
  exact (diamondPolar_body hc hv hi).2.2.2.1

private lemma gap_pos (hz : z ∈ interior (K : Set (E n))) (u : UnitSphere n) :
    0 < gap K z u := by
  obtain ⟨r, hr, h⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (mem_interior_iff_mem_nhds.mp hz)
  have hu := mem_sphere_zero_iff_norm.mp u.property
  have hx : z + r • u.val ∈ (K : Set (E n)) := h (by
    simp [mem_closedBall, dist_eq_norm, norm_smul, hu, abs_of_pos hr])
  have he := inner_le_bodySupport (K := K) hx u.val
  rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hu,
    real_inner_comm _ z] at he
  unfold gap
  linarith

private lemma radial_mem (hz : z ∈ interior (K : Set (E n))) (u : UnitSphere n)
    {r : ℝ} (hr : 0 < r) : r • u.val ∈ pol K z ↔ r ≤ (gap K z u)⁻¹ := by
  rw [← one_div, le_div_iff₀ (gap_pos K hz u)]
  constructor
  · intro h
    obtain ⟨x,hx,he⟩ := (support_max K u.val).1
    have H := h (x-z) ⟨x,hx,rfl⟩
    rw [real_inner_smul_left, inner_sub_right, real_inner_comm x] at H
    unfold gap
    rw [← he]
    exact H
  · rintro h _ ⟨x,hx,rfl⟩
    rw [real_inner_smul_left, inner_sub_right, real_inner_comm x]
    exact (mul_le_mul_of_nonneg_left (sub_le_sub (inner_le_bodySupport (K := K) hx u.val) (le_refl ⟪u.val,z⟫)) hr.le).trans h

private lemma radial_integral (hz : z ∈ interior (K : Set (E n))) (u : UnitSphere n)
    (m : ℕ) (c : ℝ) (f : E n → ℝ)
    (hf : ∀ r : ℝ, 0 < r → r^(n-1) * f (r • u.val) = r^m * c) :
    (∫ r in Ioi (0 : ℝ), r^(n-1) * (pol K z).indicator f (r • u.val)) =
      ((gap K z u)⁻¹)^(m+1) / (m+1 : ℝ) * c := by
  have hp := inv_pos.mpr (gap_pos K hz u)
  calc
    _ = ∫ r in Ioi (0 : ℝ), (Iic (gap K z u)⁻¹).indicator (fun t => t^m * c) r := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro r hr
      simp only [indicator, radial_mem K hz u hr, mem_Iic]
      split <;> simp [hf r hr]
    _ = _ := by
      rw [integral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
        inter_comm, Ioi_inter_Iic, integral_mul_const, ← intervalIntegral.integral_of_le hp.le,
        integral_pow, zero_pow (Nat.succ_ne_zero _), sub_zero]

theorem polarVolume_integral (hz : z ∈ interior (K : Set (E n))) :
    polarVolume K z = (∫ u, ((bodySupport K u.val - ⟪u.val,z⟫)⁻¹)^n ∂σ n) / (n : ℝ) := by
  have hc := pol_compact K hz
  have hi : Integrable ((pol K z).indicator (1 : E n → ℝ)) (euclideanVolume n) :=
    (integrableOn_const hc.measure_lt_top.ne).integrable_indicator hc.measurableSet
  change (euclideanVolume n).real (pol K z) = _
  rw [← integral_indicator_one hc.measurableSet, polar_integral _ hi, ← integral_div]
  congr 1
  funext u
  have h := radial_integral K hz u (n-1) 1 1 (by simp)
  rw [mul_one, ← Nat.cast_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel (NeZero.pos n)] at h
  exact h

theorem polarVolume_affine (S : Set (E n)) (T : E n ≃ₗ[ℝ] E n) (b z : E n) :
    diamondPolar ((fun y => y - (T z + b)) '' ((fun x => T x + b) '' S)) =
      LinearMap.adjoint T.symm.toLinearMap '' diamondPolar ((fun x => x - z) '' S) ∧
    polarVolume ((fun x => T x + b) '' S) (T z + b) =
      |T.det.val|⁻¹ * polarVolume S z := by
  have he : (fun y => y - (T z + b)) '' ((fun x => T x + b) '' S) =
      T '' ((fun x => x - z) '' S) := by
    simp only [image_image, map_sub, add_sub_add_right_eq_sub]
  rw [he, diamondPolar_image]
  refine ⟨rfl, ?_⟩
  let v := stdOrthonormalBasis ℝ (E n)
  have hd : LinearMap.det (LinearMap.adjoint T.symm.toLinearMap) = T.det.val⁻¹ := by
    rw [← LinearMap.det_toMatrix v.toBasis, LinearMap.toMatrix_adjoint v v,
      Matrix.det_conjTranspose, LinearMap.det_toMatrix, star_trivial,
      ← LinearEquiv.coe_det, LinearEquiv.det_symm]
    rw [map_inv, Units.val_inv_eq_inv_val]
  unfold polarVolume
  rw [he, diamondPolar_image, Measure.addHaar_image_linearMap, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (abs_nonneg _), hd, abs_inv]

private def density (K : ConvexBody (E n)) (z : E n) (u : UnitSphere n) :=
  ((gap K z u)⁻¹)^n

private lemma density_cont (hz : z ∈ interior (K : Set (E n))) :
    Continuous (density K z) := by
  exact (((continuous_bodySupport K).comp continuous_subtype_val |>.sub
    (continuous_subtype_val.inner continuous_const)).inv₀
      (fun u => (gap_pos K hz u).ne')).pow n

private lemma sphere_int {V : Type} [NormedAddCommGroup V] {f : UnitSphere n → V}
    (hf : Continuous f) : Integrable f (σ n) := by
  have : IsFiniteMeasure (σ n) := by unfold σ; infer_instance
  exact hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem polarVolume_strictConvexOn :
    StrictConvexOn ℝ (interior (K : Set (E n))) (polarVolume K) := by
  refine ⟨K.convex.interior, ?_⟩
  intro x hx y hy hxy a b ha hb hab
  have hz := K.convex.interior hx hy ha.le hb.le hab
  let w := a • x + b • y
  have hp : 0 < n := NeZero.pos n
  have hs : StrictConvexOn ℝ (Ioi 0) (fun t : ℝ => (t⁻¹)^n) := by
    simpa only [zpow_neg, zpow_natCast, inv_pow] using
      (strictConvexOn_zpow (m := -(n : ℤ)) (by omega) (by omega))
  have he (u : UnitSphere n) : gap K w u = a • gap K x u + b • gap K y u := by
    simp only [w, gap, inner_add_right, real_inner_smul_right, smul_eq_mul]
    linear_combination -bodySupport K u.val * hab
  let f := fun u => a * density K x u + b * density K y u - density K w u
  have hf : Continuous f := ((continuous_const.mul (density_cont K hx)).add
    (continuous_const.mul (density_cont K hy))).sub (density_cont K hz)
  have hn : 0 ≤ f := by
    intro u
    apply sub_nonneg.mpr
    unfold density
    rw [he]
    exact hs.convexOn.2 (gap_pos K hx u) (gap_pos K hy u) ha.le hb.le hab
  let u : UnitSphere n := ⟨‖x-y‖⁻¹ • (x-y), by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxy))]⟩
  have hu : gap K x u ≠ gap K y u := by
    intro h
    have h0 : ⟪u.val,x-y⟫ = 0 := by
      rw [inner_sub_right]
      unfold gap at h
      linarith
    simp only [u, real_inner_smul_left, real_inner_self_eq_norm_sq] at h0
    exact (mul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxy)))
      (pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxy)))) h0
  have hfu : f u ≠ 0 := by
    apply ne_of_gt
    apply sub_pos.mpr
    unfold density
    rw [he]
    exact hs.2 (gap_pos K hx u) (gap_pos K hy u) hu ha hb hab
  have : (σ n).IsOpenPosMeasure := by unfold σ; infer_instance
  have h := integral_pos_of_integrable_nonneg_nonzero hf (sphere_int hf) hn hfu
  have ix := (sphere_int (density_cont K hx)).const_mul a
  have iy := (sphere_int (density_cont K hy)).const_mul b
  unfold f at h
  erw [integral_sub (ix.add iy) (sphere_int (density_cont K hz)), integral_add ix iy,
    integral_const_mul, integral_const_mul] at h
  rw [polarVolume_integral K hz, polarVolume_integral K hx, polarVolume_integral K hy,
    smul_eq_mul, smul_eq_mul, ← mul_div_assoc, ← mul_div_assoc, ← add_div]
  exact div_lt_div_of_pos_right (sub_pos.mp h) (by positivity)

private lemma polar_moment (hz : z ∈ interior (K : Set (E n))) (L : E n →L[ℝ] ℝ) :
    L (((n : ℝ) + 1) • ∫ y in pol K z, y ∂euclideanVolume n) =
    ∫ u, ((gap K z u)⁻¹)^(n+1) * L u.val ∂σ n := by
  have hc := pol_compact K hz
  have hi : IntegrableOn (fun y => y) (pol K z) (euclideanVolume n) :=
    continuous_id.continuousOn.integrableOn_compact hc
  have hL : IntegrableOn (fun y => L y) (pol K z) (euclideanVolume n) :=
    L.continuous.continuousOn.integrableOn_compact hc
  rw [map_smul, ← L.integral_comp_comm hi, ← integral_indicator hc.measurableSet,
    polar_integral _ (hL.integrable_indicator hc.measurableSet), smul_eq_mul,
    ← integral_const_mul]
  congr 1
  funext u
  have h := radial_integral K hz u n (L u.val) (fun y => L y) (by
    intro r hr
    rw [map_smul, smul_eq_mul, ← mul_assoc, ← pow_succ, Nat.sub_add_cancel (NeZero.pos n)])
  rw [h]
  field_simp

private def D (K : ConvexBody (E n)) (x : E n) (u : UnitSphere n) : E n →L[ℝ] ℝ :=
  ((n : ℝ) * ((gap K x u)⁻¹)^(n+1)) • innerSL ℝ u.val

private lemma density_diff (hz : z ∈ interior (K : Set (E n))) (u : UnitSphere n) :
    HasFDerivAt (fun x => density K x u) (D K z u) z := by
  have hg : HasFDerivAt (fun x => gap K x u) (-(innerSL ℝ u.val)) z :=
    (innerSL ℝ u.val).hasFDerivAt.const_sub _
  have h := (hasDerivAt_zpow (-(n : ℤ)) (gap K z u)
    (Or.inl (gap_pos K hz u).ne')).comp_hasFDerivAt z hg
  simp only [show -(n : ℤ) - 1 = -((n+1 : ℕ) : ℤ) by omega, Function.comp_def,
    zpow_neg, zpow_natCast, Int.cast_neg, Int.cast_natCast, neg_mul,
    neg_smul, smul_neg, neg_neg] at h
  simpa only [density, D, inv_pow] using h


private lemma D_cont (hz : z ∈ interior (K : Set (E n))) : Continuous (D K z) := by
  have hg : Continuous (gap K z) := ((continuous_bodySupport K).comp continuous_subtype_val).sub
    (continuous_subtype_val.inner continuous_const)
  exact (continuous_const.mul ((hg.inv₀ (fun u => (gap_pos K hz u).ne')).pow _)).smul
    ((innerSL ℝ).continuous.comp continuous_subtype_val)

private lemma density_integral_diff (hz : z ∈ interior (K : Set (E n))) :
    HasFDerivAt (fun x => ∫ u, density K x u ∂σ n) (∫ u, D K z u ∂σ n) z := by
  have : IsFiniteMeasure (σ n) := by unfold σ; infer_instance
  obtain ⟨r, hr, h⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (isOpen_interior.mem_nhds hz)
  let S := closedBall z r ×ˢ (univ : Set (UnitSphere n))
  have hc : IsCompact S := (isCompact_closedBall z r).prod isCompact_univ
  have hg : Continuous (fun p : E n × UnitSphere n => gap K p.1 p.2) :=
    ((continuous_bodySupport K).comp (continuous_subtype_val.comp continuous_snd)).sub
      ((continuous_subtype_val.comp continuous_snd).inner continuous_fst)
  have hd : ContinuousOn (fun p => D K p.1 p.2) S := by
    have hi := hg.continuousOn.inv₀ (s := S) (fun p hp => (gap_pos K (h hp.1) p.2).ne')
    exact (continuousOn_const.mul (hi.pow _)).smul
      ((innerSL ℝ).continuous.comp (continuous_subtype_val.comp continuous_snd)).continuousOn
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuousOn hd
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (F := density K) (F' := D K)
    (bound := fun _ => C) (closedBall_mem_nhds z hr) ?_ (sphere_int (density_cont K hz))
    (D_cont K hz).aestronglyMeasurable ?_ (integrable_const _) ?_
  · filter_upwards [isOpen_interior.mem_nhds hz] with x hx
    exact (density_cont K hx).aestronglyMeasurable
  · exact ae_of_all _ fun u x hx => hC (x,u) ⟨hx, mem_univ _⟩
  · exact ae_of_all _ fun u x hx => density_diff K (h hx) u

theorem polarVolume_gradient (hz : z ∈ interior (K : Set (E n))) :
    HasGradientAt (polarVolume K)
      (((n : ℝ) + 1) • ∫ y in diamondPolar ((fun x => x - z) '' (K : Set (E n))),
        y ∂euclideanVolume n) z := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have h := (density_integral_diff K hz).const_smul (n : ℝ)⁻¹
  have hd : (n : ℝ)⁻¹ • (∫ u, D K z u ∂σ n) =
      InnerProductSpace.toDual ℝ (E n)
        (((n : ℝ) + 1) • ∫ y in pol K z, y ∂euclideanVolume n) := by
    ext v
    rw [ContinuousLinearMap.smul_apply, ContinuousLinearMap.integral_apply
      (sphere_int (D_cont K hz))]
    change (n : ℝ)⁻¹ * (∫ u, D K z u v ∂σ n) =
      ⟪((n : ℝ) + 1) • ∫ y in pol K z, y ∂euclideanVolume n, v⟫
    rw [real_inner_comm v, ← innerSL_apply_apply ℝ, polar_moment K hz (innerSL ℝ v),
      ← integral_const_mul]
    congr 1
    funext u
    rw [D, ContinuousLinearMap.smul_apply, smul_eq_mul, innerSL_apply_apply,
      innerSL_apply_apply, real_inner_comm v]
    have hn : (n : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
    field_simp
  rw [hd] at h
  apply h.congr_of_eventuallyEq
  filter_upwards [isOpen_interior.mem_nhds hz] with x hx
  rw [polarVolume_integral K hx, Pi.smul_apply, smul_eq_mul, div_eq_inv_mul]
  rfl

end A056.Geometry
