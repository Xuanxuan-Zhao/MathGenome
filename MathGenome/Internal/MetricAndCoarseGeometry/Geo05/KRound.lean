import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.KRound
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.KPlanes
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.KModels
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.SegmentLaws
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

noncomputable section

open unitInterval
open scoped RealInnerProductSpace NNReal ENNReal

namespace Geo05.KRound

open KPlanes
open InnerProductGeometry (angle)

theorem metric : Spec.metric := sphericalMetric

/-- An ambient orthogonal transformation restricted to the round sphere. -/
def orthogonalEquiv (κ : ℝ) (A : Ambient ≃ₗᵢ[ℝ] Ambient) : Spherical κ ≃ Spherical κ where
  toFun x := ⟨A x.point, (A.norm_map _).trans x.unit⟩
  invFun x := ⟨A.symm x.point, (A.symm.norm_map _).trans x.unit⟩
  left_inv x := Spherical.ext (A.symm_apply_apply x.point)
  right_inv x := Spherical.ext (A.apply_symm_apply x.point)

theorem orthogonalEquiv_dist (κ : ℝ) (A : Ambient ≃ₗᵢ[ℝ] Ambient) (x y : Spherical κ) :
    sphericalDist κ (orthogonalEquiv κ A x) (orthogonalEquiv κ A y) =
      sphericalDist κ x y := by
  change Real.arccos ⟪A x.point, A y.point⟫ / Real.sqrt κ = _
  rw [A.inner_map_map]
  rfl

theorem orthogonalEquiv_isometry {κ : ℝ} [Fact (0 < κ)]
    (A : Ambient ≃ₗᵢ[ℝ] Ambient) : Isometry (orthogonalEquiv κ A) :=
  isometry_iff_dist_eq.mpr (orthogonalEquiv_dist κ A)

theorem orthogonalAction : Spec.orthogonalAction :=
  fun κ A => ⟨orthogonalEquiv κ A, fun _ => rfl, orthogonalEquiv_dist κ A⟩

theorem moveToPole : Spec.moveToPole := by
  intro κ x
  let y := sphericalPole κ
  exact ⟨(ℝ ∙ (x.point - y.point))ᗮ.reflection,
    Submodule.reflection_sub (x.unit.trans y.unit.symm)⟩

theorem transverseAction : Spec.transverseAction := by
  intro B
  exact ⟨(LinearIsometryEquiv.refl ℝ ℝ).withLpProdCongr 2 B, fun _ _ => rfl⟩

private theorem polar_zero (κ : ℝ) (u : Direction) :
    sphericalPolar κ 0 u = sphericalPole κ := by
  apply Spherical.ext
  simp [KPlanes.Spec.sphericalPolar, KPlanes.Spec.sphericalPole]

private theorem pole_inner (κ : ℝ) (x : Spherical κ) :
    ⟪(sphericalPole κ).point, x.point⟫ = x.point.fst := by
  simp [KPlanes.Spec.sphericalPole, WithLp.prod_inner_apply]

private theorem polar_coordinates (κ : ℝ) (x : Spherical κ) :
    ∃ u : Direction, x = sphericalPolar κ (Real.arccos x.point.fst) u := by
  let r := Real.arccos x.point.fst
  have hbound := real_inner_mem_Icc_of_norm_eq_one (sphericalPole κ).unit x.unit
  rw [pole_inner] at hbound
  have hc : Real.cos r = x.point.fst := Real.cos_arccos hbound.1 hbound.2
  have hs : Real.sin r = ‖x.point.snd‖ := by
    have hn : x.point.fst ^ 2 + ‖x.point.snd‖ ^ 2 = 1 := by
      have h := WithLp.prod_norm_sq_eq_of_L2 x.point
      rw [x.unit, one_pow, Real.norm_eq_abs, sq_abs] at h
      exact h.symm
    have he : 1 - x.point.fst ^ 2 = ‖x.point.snd‖ ^ 2 := by linarith only [hn]
    rw [show r = Real.arccos x.point.fst from rfl, Real.sin_arccos, he,
      Real.sqrt_sq (norm_nonneg _)]
  suffices ∃ u : Direction, Real.sin r • u.val = x.point.snd by
    obtain ⟨u, hu⟩ := this
    refine ⟨u, Spherical.ext ?_⟩
    exact (WithLp.equiv 2 _).injective (Prod.ext hc.symm hu.symm)
  by_cases h : Real.sin r = 0
  · have hx : x.point.snd = 0 := norm_eq_zero.mp (hs.symm.trans h)
    exact ⟨⟨EuclideanSpace.single 0 1, by simp⟩, by simp [h, hx]⟩
  · let u : Direction := ⟨(Real.sin r)⁻¹ • x.point.snd, by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_nonneg (hs ▸ norm_nonneg _),
        ← hs, inv_mul_cancel₀ h]⟩
    refine ⟨u, ?_⟩
    change Real.sin r • ((Real.sin r)⁻¹ • x.point.snd) = x.point.snd
    rw [smul_smul, mul_inv_cancel₀ h, one_smul]

private theorem scaledPoleDist (κ : ℝ) (hκ : 0 < κ) (x : Spherical κ) :
    Real.sqrt κ * sphericalDist κ (sphericalPole κ) x = Real.arccos x.point.fst := by
  unfold sphericalDist KPlanes.Spec.sphericalDist
  rw [pole_inner]
  field_simp [(Real.sqrt_pos.2 hκ).ne']

theorem polarNormalForm : Spec.polarNormalForm := by
  intro κ hκ x
  dsimp only
  change x.point ≠ -(sphericalPole κ).point ↔
    0 ≤ Real.sqrt κ * sphericalDist κ (sphericalPole κ) x ∧
    Real.sqrt κ * sphericalDist κ (sphericalPole κ) x < Real.pi ∧
    ∃ u : Direction, x = sphericalPolar κ (Real.sqrt κ * sphericalDist κ (sphericalPole κ) x) u
  rw [scaledPoleDist κ hκ]
  have hbound := real_inner_mem_Icc_of_norm_eq_one (sphericalPole κ).unit x.unit
  have hanti := inner_eq_neg_one_iff_of_norm_eq_one
    (𝕜 := ℝ) x.unit (sphericalPole κ).unit
  rw [real_inner_comm, pole_inner] at hanti
  rw [pole_inner] at hbound
  constructor
  · intro hx
    exact ⟨Real.arccos_nonneg _, Real.arccos_lt_pi.mpr
      (lt_of_le_of_ne hbound.1 (Ne.symm (fun h => hx (hanti.mp h)))),
      polar_coordinates κ x⟩
  · rintro ⟨_, h, _⟩ hx
    exact (ne_of_gt (Real.arccos_lt_pi.mp h)) (hanti.mpr hx)

theorem polarDirectionUnique : Spec.polarDirectionUnique := by
  intro κ r hr hπ u v huv
  have h := congrArg (fun x : Spherical κ => x.point.snd) huv
  change Real.sin r • u.val = Real.sin r • v.val at h
  apply Subtype.ext
  exact smul_right_injective Flat (Real.sin_pos_of_pos_of_lt_pi hr hπ).ne' h

private theorem polar_inner (κ r s : ℝ) (u v : Direction) :
    ⟪(sphericalPolar κ r u).point, (sphericalPolar κ s v).point⟫ =
      Real.cos r * Real.cos s + Real.sin r * Real.sin s * ⟪u.val, v.val⟫ := by
  simp only [sphericalPolar, KPlanes.Spec.sphericalPolar, WithLp.prod_inner_apply,
    RCLike.inner_apply, conj_trivial, real_inner_smul_left, real_inner_smul_right]
  ring

theorem cosineLaw : Spec.cosineLaw := by
  intro κ hκ r s u v
  rw [sphericalPolarDist]
  unfold Specs.Geo05.KModels.oppositeLengthValue
  rw [ite_eq_right hκ.ne', ite_eq_left hκ]
  simp only [← mul_div_assoc, mul_div_cancel_left₀ _ (Real.sqrt_pos.2 hκ).ne',
    ← InnerProductGeometry.inner_eq_cos_angle_of_norm_eq_one u.property v.property]

theorem directionAngleTriangle : Spec.directionAngleTriangle :=
  fun u v w => InnerProductGeometry.angle_le_angle_add_angle u.val v.val w.val

/-- Two radii in a single direction are separated by their arclength difference. -/
theorem sameRadiusDist (κ r s : ℝ) (u : Direction)
    (hr : 0 ≤ r) (hrπ : r ≤ Real.pi) (hs : 0 ≤ s) (hsπ : s ≤ Real.pi) :
    sphericalDist κ (sphericalPolar κ r u) (sphericalPolar κ s u) =
      |r - s| / Real.sqrt κ := by
  change KPlanes.Spec.sphericalDist κ (KPlanes.Spec.sphericalPolar κ r u)
    (KPlanes.Spec.sphericalPolar κ s u) = _
  rw [sphericalPolarDist κ r s u u, inner_self_eq_one_of_norm_eq_one u.property, mul_one,
    ← Real.cos_sub, ← Real.cos_abs, Real.arccos_cos (abs_nonneg _)]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem cos_scaledDist (κ : ℝ) (hκ : 0 < κ) (x y : Spherical κ) :
    Real.cos (Real.sqrt κ * sphericalDist κ x y) = ⟪x.point, y.point⟫ := by
  have hb := real_inner_mem_Icc_of_norm_eq_one x.unit y.unit
  change Real.cos (Real.sqrt κ * (Real.arccos ⟪x.point, y.point⟫ / Real.sqrt κ)) = _
  rw [← mul_div_assoc, mul_div_cancel_left₀ _ (Real.sqrt_pos.2 hκ).ne', Real.cos_arccos hb.1 hb.2]

/-- On positive legs shorter than a half great circle, the comparison-angle
formula recovers the angle of the polar directions. -/
theorem comparisonAngle_polar (κ r s : ℝ) (hκ : 0 < κ)
    (hr : 0 < r) (hrπ : r < Real.pi) (hs : 0 < s) (hsπ : s < Real.pi) (u v : Direction) :
    KModels.comparisonAngle κ (r / Real.sqrt κ) (s / Real.sqrt κ)
      (sphericalDist κ (sphericalPolar κ r u) (sphericalPolar κ s v)) = angle u.val v.val := by
  have hx := cos_scaledDist κ hκ (sphericalPolar κ r u) (sphericalPolar κ s v)
  rw [polar_inner] at hx
  change Real.arccos (Specs.Geo05.KModels.angleCosineValue κ _ _ _) = _
  unfold Specs.Geo05.KModels.angleCosineValue
  rw [ite_eq_right hκ.ne', ite_eq_left hκ]
  simp only [← mul_div_assoc, mul_div_cancel_left₀ _ (Real.sqrt_pos.2 hκ).ne']
  rw [hx, add_sub_cancel_left, mul_div_cancel_left₀ _
    (mul_pos (Real.sin_pos_of_pos_of_lt_pi hr hrπ) (Real.sin_pos_of_pos_of_lt_pi hs hsπ)).ne']
  simp [InnerProductGeometry.angle, u.property, v.property]

/-- In the spherical model, a length is below the comparison cutoff exactly
when its angular rescaling is below π. -/
theorem lt_cutoff_iff (κ a : ℝ) (hκ : 0 < κ) :
    ENNReal.ofReal a < KModels.D κ ↔ Real.sqrt κ * a < Real.pi := by
  have hroot := Real.sqrt_pos.2 hκ
  have hD : KModels.D κ = ENNReal.ofReal (Real.pi / Real.sqrt κ) := ite_eq_left hκ
  rw [hD, ENNReal.ofReal_lt_ofReal_iff (div_pos Real.pi_pos hroot),
    lt_div_iff₀ hroot, mul_comm a]

theorem radialGeodesic : Spec.radialGeodesic := by
  intro κ hκ m hm r u hr hrπ
  let f : I → Spherical κ := fun t => sphericalPolar κ ((t : ℝ) * r) u
  have h₀ : f 0 = sphericalPole κ := by simpa [f] using polar_zero κ u
  have h₁ : f 1 = sphericalPolar κ r u := by simp [f]
  have hdist (x y : Spherical κ) : dist x y = sphericalDist κ x y :=
    congrFun (congrFun hm x) y
  have hrad (t : I) : 0 ≤ (t : ℝ) * r ∧ (t : ℝ) * r ≤ r :=
    ⟨mul_nonneg t.property.1 hr, mul_le_of_le_one_left hr t.property.2⟩
  have hspeed (s t : I) : dist (f s) (f t) = dist s t * (r / Real.sqrt κ) := by
    rw [hdist]
    change sphericalDist κ (sphericalPolar κ ((s : ℝ) * r) u)
      (sphericalPolar κ ((t : ℝ) * r) u) = |(s : ℝ) - (t : ℝ)| * (r / Real.sqrt κ)
    rw [sameRadiusDist κ _ _ u (hrad s).1 ((hrad s).2.trans hrπ.le)
      (hrad t).1 ((hrad t).2.trans hrπ.le), ← sub_mul, abs_mul, abs_of_nonneg hr, mul_div_assoc]
  let L : ℝ≥0 := ⟨r / Real.sqrt κ, by positivity⟩
  have hlip : LipschitzWith L f :=
    LipschitzWith.of_dist_le_mul (fun s t => (hspeed s t).le.trans_eq (mul_comm _ _))
  let p : Path (sphericalPole κ) (sphericalPolar κ r u) :=
    ⟨⟨f, hlip.continuous⟩, h₀, h₁⟩
  have hend : dist (sphericalPole κ) (sphericalPolar κ r u) = r / Real.sqrt κ := by
    exact (hdist _ _).trans (sphericalPoleDist κ r u hr hrπ.le)
  refine ⟨⟨p, fun s t => (hspeed s t).trans (by rw [hend])⟩, fun _ => rfl, ?_⟩
  intro q
  apply Subtype.ext
  apply Path.ext
  funext t
  change q.val t = f t
  let a := (t : ℝ) * r
  have hstart : sphericalDist κ (sphericalPole κ) (q.val t) = a / Real.sqrt κ := by
    rw [← hdist, SegmentLaws.dist_source, hend, mul_div_assoc]
  have hfinish : sphericalDist κ (q.val t) (sphericalPolar κ r u) =
      (r - a) / Real.sqrt κ := by
    rw [← hdist, SegmentLaws.dist_target, hend, ← mul_div_assoc, sub_mul, one_mul]
  by_cases ha : a = 0
  · change q.val t = sphericalPolar κ a u
    rw [ha, polar_zero]
    exact (dist_eq_zero.mp (by rw [hdist, hstart, ha, zero_div])).symm
  have ha' : 0 < a := lt_of_le_of_ne (hrad t).1 (Ne.symm ha)
  obtain ⟨v, hv⟩ := polar_coordinates κ (q.val t)
  have harc : Real.arccos (q.val t).point.fst = a := by
    rw [← scaledPoleDist κ hκ, hstart, ← mul_div_assoc, mul_div_cancel_left₀ _ (Real.sqrt_pos.2 hκ).ne']
  rw [harc] at hv
  have hcos := cos_scaledDist κ hκ (q.val t) (sphericalPolar κ r u)
  rw [hfinish, ← mul_div_assoc, mul_div_cancel_left₀ _ (Real.sqrt_pos.2 hκ).ne',
    hv, polar_inner, Real.cos_sub, mul_comm (Real.cos r), mul_comm (Real.sin r)] at hcos
  have hsin : Real.sin a * Real.sin r ≠ 0 :=
    (mul_pos (Real.sin_pos_of_pos_of_lt_pi ha' ((hrad t).2.trans_lt hrπ))
      (Real.sin_pos_of_pos_of_lt_pi (ha'.trans_le (hrad t).2) hrπ)).ne'
  have hinner : ⟪v.val, u.val⟫ = 1 := by
    apply mul_left_cancel₀ hsin
    rw [mul_one]
    exact (add_left_cancel hcos).symm
  have huv : v = u := Subtype.ext
    ((inner_eq_one_iff_of_norm_eq_one v.property u.property).mp hinner)
  exact hv.trans (congrArg (sphericalPolar κ a) huv)

/-- A short segment to any endpoint from the pole is unique in the round metric. -/
theorem poleShortGeodesic {κ : ℝ} [Fact (0 < κ)] (x : Spherical κ)
    (hx : ENNReal.ofReal (dist (sphericalPole κ) x) < KModels.D κ) :
    ∃ p : GeodesicSegment (sphericalPole κ) x,
      ∀ q : GeodesicSegment (sphericalPole κ) x, q = p := by
  have hκ : 0 < κ := Fact.out
  let r := Real.arccos x.point.fst
  have hr : r < Real.pi := by
    change Real.arccos x.point.fst < Real.pi
    rw [← scaledPoleDist κ hκ]
    exact (lt_cutoff_iff κ _ hκ).mp hx
  obtain ⟨u, hu⟩ := polar_coordinates κ x
  obtain ⟨p, _, hp⟩ := radialGeodesic κ hκ inferInstance rfl r u (Real.arccos_nonneg _) hr
  rw [hu]
  exact ⟨p, hp⟩

end Geo05.KRound
