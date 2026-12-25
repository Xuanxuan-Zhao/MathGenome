import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_Poncelet
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_NestedChords

namespace JointGeometry.GEO03.Poncelet

open Set AffineMap
open scoped RealInnerProductSpace

local notation "E₂" => EuclideanSpace ℝ (Fin 2)

variable {V P : Type*} [AddCommGroup V] [Module ℝ V] [AddTorsor V P]

private theorem mem_boundary_norm (K : E₂ ≃ᵃ[ℝ] P) (p : P) :
    p ∈ boundary K ↔ ‖K.symm p‖ = 1 := by
  change dist (K.symm p) 0 = 1 ↔ _
  rw [dist_zero_right]

private theorem mem_inside_norm (K : E₂ ≃ᵃ[ℝ] P) (p : P) :
    p ∈ inside K ↔ ‖K.symm p‖ < 1 := by
  change dist (K.symm p) 0 < 1 ↔ _
  rw [dist_zero_right]

private theorem contact_mem_filled (C : E₂ ≃ᵃ[ℝ] P) {u : E₂}
    (hu : u ∈ Metric.sphere (0 : E₂) 1) : C u ∈ filled C := by
  change dist (C.symm (C u)) 0 ≤ 1
  rw [C.symm_apply_apply]
  exact (Metric.mem_sphere.mp hu).le

private theorem center_mem_inside (C : E₂ ≃ᵃ[ℝ] P) : C 0 ∈ inside C := by
  rw [mem_inside_norm, C.symm_apply_apply, norm_zero]
  exact zero_lt_one

private theorem exterior_norm {K C : E₂ ≃ᵃ[ℝ] P} (h : StrictlyNested K C)
    {p : P} (hp : p ∈ boundary K) : 1 < ‖C.symm p‖ := by
  by_contra! hn
  have hf : p ∈ filled C := by
    change dist (C.symm p) 0 ≤ 1
    simpa only [dist_zero_right] using hn
  exact (ne_of_lt ((mem_inside_norm K p).mp (h hf))) ((mem_boundary_norm K p).mp hp)

theorem outer_tangent_disjoint : Specs.GEO03.Poncelet.OuterTangentDisjoint := by
  intro V P _ _ _ K C hn u hu
  rw [Set.disjoint_left]
  intro x hx hc
  have hs := (tangentLine_support K u hu).2.1 x (hn hc)
  exact hs.ne (show ⟪u, K.symm x⟫ = 1 from hx)

private theorem coord_inner (x y : E₂) : ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, mul_comm]

private theorem coord_norm (x : E₂) : ‖x‖ ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

private def cross (x y : E₂) : ℝ := x 0 * y 1 - x 1 * y 0

private theorem coords_eq {x y : E₂} (h₀ : x 0 = y 0) (h₁ : x 1 = y 1) : x = y := by
  ext i
  fin_cases i
  · exact h₀
  · exact h₁

private theorem map_line_parameter {W Q : Type*} [AddCommGroup W] [Module ℝ W]
    [AddTorsor W Q] (f : P ≃ᵃ[ℝ] Q) (p q : P) (t : ℝ) :
    f (lineMap p q t) = lineMap (f p) (f q) t := by
  exact f.toAffineMap.apply_lineMap p q t

private theorem tangent_eq_range (C : E₂ ≃ᵃ[ℝ] P) {p : P} {u : E₂}
    (hu : u ∈ Metric.sphere (0 : E₂) 1) (hp : p ∈ tangentLine C u)
    (hne : p ≠ C u) :
    tangentLine C u = range (lineMap (k := ℝ) p (C u)) := by
  have hnorm : ‖u‖ = 1 := by simpa [dist_zero_right] using hu
  have hunit : (u 0)^2 + (u 1)^2 = 1 := by
    rw [← coord_norm, hnorm, one_pow]
  have hpu : ⟪u, C.symm p⟫ = 1 := hp
  have huu : ⟪u, u⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hnorm, one_pow]
  have horth (w : E₂) (hw : ⟪u, w⟫ = 0) :
      w 0 = -(u 1) * cross u w ∧ w 1 = u 0 * cross u w := by
    rw [coord_inner] at hw
    unfold cross
    constructor
    · linear_combination w 0 * (-hunit) + u 0 * hw
    · linear_combination w 1 * (-hunit) + u 1 * hw
  ext x
  constructor
  · intro hx
    have hxu : ⟪u, C.symm x⟫ = 1 := hx
    let a := C.symm x - C.symm p
    let d := u - C.symm p
    have ha : ⟪u, a⟫ = 0 := by simp [a, inner_sub_right, hxu, hpu]
    have hd : ⟪u, d⟫ = 0 := by rw [show d = u - C.symm p from rfl, inner_sub_right, huu, hpu, sub_self]
    obtain ⟨ha₀, ha₁⟩ := horth a ha
    obtain ⟨hd₀, hd₁⟩ := horth d hd
    have hdet : cross u d ≠ 0 := by
      intro he
      have hz : d = 0 := coords_eq (by simp [hd₀, he]) (by simp [hd₁, he])
      exact hne (C.symm.injective (by simpa [d] using (sub_eq_zero.mp hz).symm))
    let t := cross u a / cross u d
    have ht : t * cross u d = cross u a := div_mul_cancel₀ _ hdet
    have hvec : a = t • d := by
      apply coords_eq
      · change a 0 = t * d 0
        rw [ha₀, hd₀, ← ht]
        ring
      · change a 1 = t * d 1
        rw [ha₁, hd₁, ← ht]
        ring
    refine ⟨t, C.symm.injective ?_⟩
    rw [map_line_parameter, lineMap_apply_module', C.symm_apply_apply]
    exact (sub_eq_iff_eq_add.mp hvec).symm
  · rintro ⟨t, rfl⟩
    change ⟪u, C.symm (lineMap p (C u) t)⟫ = 1
    rw [map_line_parameter, lineMap_apply_module', C.symm_apply_apply, inner_add_right,
      real_inner_smul_right, inner_sub_right, huu, hpu]
    ring

/-- The line parameter is zero at the boundary point and one at the interior point.
The other boundary root is therefore strictly greater than one. -/
private theorem secant_parameter {K : E₂ ≃ᵃ[ℝ] P} {p y : P}
    (hp : p ∈ boundary K) (hy : y ∈ inside K) :
    ∃ t : ℝ, 1 < t ∧ ∀ s : ℝ, lineMap p y s ∈ boundary K ↔ s = 0 ∨ s = t := by
  let a := K.symm p
  let b := K.symm y - a
  have ha : ‖a‖ = 1 := (mem_boundary_norm K p).mp hp
  have hy' : ‖K.symm y‖ < 1 := (mem_inside_norm K y).mp hy
  have hb : 0 < ‖b‖ ^ 2 := by
    apply pow_pos (norm_pos_iff.mpr _)
    intro hz
    have he : K.symm y = a := sub_eq_zero.mp hz
    rw [he, ha] at hy'
    exact (lt_irrefl _ hy')
  let t := -(2 * ⟪a, b⟫) / ‖b‖ ^ 2
  have ht : t * ‖b‖ ^ 2 = -(2 * ⟪a, b⟫) := div_mul_cancel₀ _ hb.ne'
  have hnorm (s : ℝ) : ‖K.symm (lineMap p y s)‖ ^ 2 - 1 =
      s * (s - t) * ‖b‖ ^ 2 := by
    rw [map_line_parameter, lineMap_apply_module', add_comm]
    change ‖a + s • b‖ ^ 2 - 1 = _
    rw [norm_add_sq_real, ha, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
      mul_pow, sq_abs]
    linear_combination s * ht
  have hsq (s : ℝ) : lineMap p y s ∈ boundary K ↔
      ‖K.symm (lineMap p y s)‖ ^ 2 = 1 := by
    rw [mem_boundary_norm]
    simpa only [one_pow] using
      (sq_eq_sq₀ (norm_nonneg (K.symm (lineMap p y s))) (zero_le_one : 0 ≤ (1 : ℝ))).symm
  refine ⟨t, ?_, ?_⟩
  · have h := hnorm 1
    rw [lineMap_apply_one, one_mul] at h
    have hs := (sq_lt_sq₀ (norm_nonneg (K.symm y)) (zero_le_one : 0 ≤ (1 : ℝ))).2 hy'
    have hm : (1 - t) * ‖b‖ ^ 2 < 0 := by linarith
    exact sub_neg.mp (neg_of_mul_neg_left hm hb.le)
  · intro s
    rw [hsq, ← sub_eq_zero, hnorm, mul_eq_zero, mul_eq_zero, sub_eq_zero]
    simp [hb.ne']

theorem contact_between_endpoints : Specs.GEO03.Poncelet.ContactBetweenEndpoints := by
  intro V P _ _ _ K C hn p hp u hu hpu
  have hy : C u ∈ inside K := hn (contact_mem_filled C hu)
  have hne : p ≠ C u := by
    intro he
    exact ((mem_inside_norm K p).mp (he ▸ hy)).ne ((mem_boundary_norm K p).mp hp)
  obtain ⟨t, ht, hroots⟩ := secant_parameter hp hy
  let q := lineMap p (C u) t
  have ht0 : 0 < t := zero_lt_one.trans ht
  have hpq : p ≠ q := by
    intro he
    have hh : lineMap p (C u) (0 : ℝ) = lineMap p (C u) t := by simpa using he
    exact ht0.ne ((lineMap_eq_lineMap_iff.mp hh).resolve_left hne)
  have hmid : Sbtw ℝ p (C u) q := by
    apply sbtw_iff_mem_image_Ioo_and_ne.mpr
    refine ⟨⟨t⁻¹, ⟨inv_pos.mpr ht0, (inv_lt_one₀ ht0).2 ht⟩, ?_⟩, hpq⟩
    change lineMap p (lineMap p (C u) t) t⁻¹ = C u
    rw [lineMap_lineMap_right, inv_mul_cancel₀ ht0.ne', lineMap_apply_one]
  refine ⟨q, hpq, hmid, ?_⟩
  change tangentLine C u ∩ boundary K = {p, q}
  rw [tangent_eq_range C hu hpu hne]
  ext x
  constructor
  · rintro ⟨⟨s, rfl⟩, hs⟩
    rcases (hroots s).mp hs with rfl | rfl
    · simp
    · simp [q]
  · simp only [mem_insert_iff, mem_singleton_iff, mem_inter_iff]
    rintro (rfl | rfl)
    · exact ⟨⟨0, lineMap_apply_zero _ _⟩, hp⟩
    · exact ⟨⟨t, rfl⟩, (hroots t).2 (Or.inr rfl)⟩

private theorem cross_sq (x y : E₂) :
    cross x y ^ 2 + ⟪x, y⟫ ^ 2 = ‖x‖ ^ 2 * ‖y‖ ^ 2 := by
  rw [coord_norm x, coord_norm y, coord_inner, cross]
  ring

private theorem eq_of_contact_coordinates {x u v : E₂} (hx : 0 < ‖x‖ ^ 2)
    (hdot : ⟪x, u⟫ = ⟪x, v⟫) (hcross : cross x u = cross x v) : u = v := by
  rw [coord_inner, coord_inner] at hdot
  unfold cross at hcross
  have h₀ : ‖x‖ ^ 2 * (u 0 - v 0) = 0 := by
    rw [coord_norm]
    linear_combination x 0 * hdot - x 1 * hcross
  have h₁ : ‖x‖ ^ 2 * (u 1 - v 1) = 0 := by
    rw [coord_norm]
    linear_combination x 1 * hdot + x 0 * hcross
  exact coords_eq (sub_eq_zero.mp ((mul_eq_zero.mp h₀).resolve_left hx.ne'))
    (sub_eq_zero.mp ((mul_eq_zero.mp h₁).resolve_left hx.ne'))

/-- Solve the tangent equation together with the prescribed signed determinant. -/
private noncomputable def contact (x : E₂) (d : ℝ) : E₂ :=
  WithLp.toLp 2 ![(x 0 - x 1 * d) / ‖x‖ ^ 2, (x 1 + x 0 * d) / ‖x‖ ^ 2]

private theorem contact_coordinates {x : E₂} (hx : 0 < ‖x‖ ^ 2) (d : ℝ) :
    ⟪x, contact x d⟫ = 1 ∧ cross x (contact x d) = d := by
  have hs := coord_norm x
  rw [coord_inner, cross]
  change x 0 * ((x 0 - x 1 * d) / ‖x‖ ^ 2) +
      x 1 * ((x 1 + x 0 * d) / ‖x‖ ^ 2) = 1 ∧
    x 0 * ((x 1 + x 0 * d) / ‖x‖ ^ 2) -
      x 1 * ((x 0 - x 1 * d) / ‖x‖ ^ 2) = d
  constructor
  · rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, div_eq_iff hx.ne']
    linear_combination -hs
  · rw [← mul_div_assoc, ← mul_div_assoc, ← sub_div, div_eq_iff hx.ne']
    linear_combination -d * hs

private theorem two_contacts (x : E₂) (hx : 1 < ‖x‖) :
    ∃ u v : E₂,
      (u ∈ Metric.sphere (0 : E₂) 1 ∧ ⟪u, x⟫ = 1 ∧ 0 < cross x u) ∧
      (v ∈ Metric.sphere (0 : E₂) 1 ∧ ⟪v, x⟫ = 1 ∧ cross x v < 0) ∧
      ∀ w ∈ Metric.sphere (0 : E₂) 1, ⟪w, x⟫ = 1 → w = u ∨ w = v := by
  have hs : 1 < ‖x‖ ^ 2 := by nlinarith
  have hs0 : 0 < ‖x‖ ^ 2 := zero_lt_one.trans hs
  let d := Real.sqrt (‖x‖ ^ 2 - 1)
  have hd : 0 < d := Real.sqrt_pos.2 (sub_pos.2 hs)
  have hd2 : d ^ 2 = ‖x‖ ^ 2 - 1 := Real.sq_sqrt (sub_nonneg.2 hs.le)
  have valid (e : ℝ) (he : e ^ 2 = d ^ 2) :
      contact x e ∈ Metric.sphere (0 : E₂) 1 ∧ ⟪contact x e, x⟫ = 1 := by
    obtain ⟨hdot, hcross⟩ := contact_coordinates hs0 e
    have h := cross_sq x (contact x e)
    rw [hdot, hcross, he, hd2, one_pow] at h
    have hnorm : ‖contact x e‖ ^ 2 = 1 := by
      apply mul_left_cancel₀ hs0.ne'
      linarith
    refine ⟨?_, (real_inner_comm _ _).trans hdot⟩
    rw [Metric.mem_sphere, dist_zero_right]
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 (hnorm.trans (one_pow 2).symm)
  obtain ⟨hu, hux⟩ := valid d rfl
  obtain ⟨hv, hvx⟩ := valid (-d) (by ring)
  have hdu := (contact_coordinates hs0 d).2
  have hdv := (contact_coordinates hs0 (-d)).2
  refine ⟨contact x d, contact x (-d), ⟨hu, hux, hdu.symm ▸ hd⟩,
    ⟨hv, hvx, hdv.symm ▸ neg_neg_of_pos hd⟩, ?_⟩
  intro w hw hwx
  have hnorm : ‖w‖ = 1 := by simpa [dist_zero_right] using hw
  have hdot : ⟪x, w⟫ = 1 := (real_inner_comm _ _).trans hwx
  have h := cross_sq x w
  rw [hnorm, hdot, one_pow, mul_one] at h
  have hprod : (cross x w - d) * (cross x w + d) = 0 := by
    linear_combination h - hd2
  rcases mul_eq_zero.mp hprod with hh | hh
  · exact Or.inl (eq_of_contact_coordinates hs0 (hdot.trans (contact_coordinates hs0 d).1.symm)
      ((sub_eq_zero.mp hh).trans hdu.symm))
  · exact Or.inr (eq_of_contact_coordinates hs0 (hdot.trans (contact_coordinates hs0 (-d)).1.symm)
      ((eq_neg_of_add_eq_zero_left hh).trans hdv.symm))

theorem two_inner_tangents : Specs.GEO03.Poncelet.TwoInnerTangents := by
  intro V P _ _ _ K C hn p hp
  obtain ⟨u, v, ⟨hu, hup, hdu⟩, ⟨hv, hvp, hdv⟩, hall⟩ :=
    two_contacts (C.symm p) (exterior_norm hn hp)
  refine ⟨tangentLine C u, tangentLine C v, ?_, ?_⟩
  · intro he
    have h1 := (tangentLine_support C u hu).2.2
    have h2 := (tangentLine_support C v hv).2.2
    change tangentLine C u ∩ filled C = {C u} at h1
    rw [he, h2] at h1
    have huv := C.injective (Set.singleton_eq_singleton_iff.mp h1.symm)
    exact (not_lt_of_gt hdu) (huv.symm ▸ hdv)
  · ext l
    simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro ⟨w, hw, rfl, hwp⟩
      rcases hall w hw hwp with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨u, hu, rfl, hup⟩
      · exact ⟨v, hv, rfl, hvp⟩

private theorem cross_linear (L : E₂ →ₗ[ℝ] E₂) (x y : E₂) :
    cross (L x) (L y) = LinearMap.det L * cross x y := by
  let B := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  let M := LinearMap.toMatrix B B L
  have coord (z : E₂) (i : Fin 2) : L z i = M i 0 * z 0 + M i 1 * z 1 := by
    have h := congrFun (LinearMap.toMatrix_mulVec_repr B B L z) i
    change (M.mulVec (fun j => z j)) i = L z i at h
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h.symm
  rw [← LinearMap.det_toMatrix B]
  change cross (L x) (L y) = M.det * cross x y
  rw [Matrix.det_fin_two, cross, cross, coord x 0, coord x 1, coord y 0, coord y 1]
  ring

private theorem sideDet_chart (o : P ≃ᵃ[ℝ] E₂) (C : E₂ ≃ᵃ[ℝ] P) (p q c : P) :
    sideDet o p q c =
      LinearMap.det (C.trans o).linear.toLinearMap * sideDet C.symm p q c := by
  let f := C.trans o
  have hd (z : P) : o z - o p = f.linear (C.symm z - C.symm p) := by
    have h := f.toAffineMap.linear_apply_vsub (C.symm z) (C.symm p)
    change f.linear (C.symm z - C.symm p) = f (C.symm z) - f (C.symm p) at h
    simpa only [f, AffineEquiv.trans_apply, C.apply_symm_apply] using h.symm
  change cross (o q - o p) (o c - o p) =
    LinearMap.det f.linear.toLinearMap * cross (C.symm q - C.symm p) (C.symm c - C.symm p)
  rw [hd q, hd c]
  exact cross_linear f.linear.toLinearMap _ _

private theorem sideDet_line_parameter (o : P ≃ᵃ[ℝ] E₂) (p q c : P) (t : ℝ) :
    sideDet o p (lineMap p q t) c = t * sideDet o p q c := by
  change cross (o (lineMap p q t) - o p) (o c - o p) = t * cross (o q - o p) (o c - o p)
  rw [map_line_parameter, lineMap_apply_module', add_sub_cancel_right]
  unfold cross
  change (t * (o q 0 - o p 0)) * (o c 1 - o p 1) -
    (t * (o q 1 - o p 1)) * (o c 0 - o p 0) =
    t * ((o q 0 - o p 0) * (o c 1 - o p 1) - (o q 1 - o p 1) * (o c 0 - o p 0))
  ring

private theorem circle_contact_side {u x z : E₂} (hu : u ∈ Metric.sphere (0 : E₂) 1)
    (hx : ⟪u, x⟫ = 1) :
    cross (u - x) (z - x) = cross x u * (1 - ⟪u, z⟫) := by
  have hn : ‖u‖ = 1 := by simpa [dist_zero_right] using hu
  have hs : (u 0)^2 + (u 1)^2 = 1 := by rw [← coord_norm, hn, one_pow]
  rw [coord_inner] at hx
  rw [coord_inner]
  unfold cross
  change (u 0 - x 0) * (z 1 - x 1) - (u 1 - x 1) * (z 0 - x 0) = _
  linear_combination (x 0 * z 1 - x 1 * z 0) * hs - (u 0 * z 1 - u 1 * z 0) * hx

/-- The parameter of the contact and the determinant of the chart change are positive,
so the sign of the chord determinant is the sign of the circle contact determinant. -/
private theorem side_contact_sign (o : P ≃ᵃ[ℝ] E₂) {C : E₂ ≃ᵃ[ℝ] P}
    (hC : Positive o C) {p q c : P} {u : E₂}
    (hu : u ∈ Metric.sphere (0 : E₂) 1) (hp : p ∈ tangentLine C u)
    (hbetween : Sbtw ℝ p (C u) q) (hc : c ∈ inside C) :
    (0 < sideDet o p q c ↔ 0 < cross (C.symm p) u) ∧
    (sideDet o p q c < 0 ↔ cross (C.symm p) u < 0) := by
  obtain ⟨t, ht, he⟩ := hbetween.mem_image_Ioo
  have ht0 : 0 < t := ht.1
  let d := LinearMap.det (C.trans o).linear.toLinearMap
  have hd : 0 < d := hC
  have hfactor : 0 < d * (1 - ⟪u, C.symm c⟫) :=
    mul_pos hd (sub_pos.2 ((tangentLine_support C u hu).2.1 c hc))
  have hcirc : sideDet C.symm p (C u) c = cross (C.symm p) u * (1 - ⟪u, C.symm c⟫) := by
    change cross (C.symm (C u) - C.symm p) (C.symm c - C.symm p) = _
    rw [C.symm_apply_apply]
    exact circle_contact_side hu hp
  have hmul : t * sideDet o p q c = (d * (1 - ⟪u, C.symm c⟫)) * cross (C.symm p) u := by
    rw [← sideDet_line_parameter, he, sideDet_chart o C, hcirc]
    change d * (cross (C.symm p) u * (1 - ⟪u, C.symm c⟫)) = _
    ring
  have heq : sideDet o p q c = (d * (1 - ⟪u, C.symm c⟫) / t) * cross (C.symm p) u := by
    apply mul_left_cancel₀ ht0.ne'
    rw [hmul, ← mul_assoc, mul_comm t, div_mul_cancel₀ _ ht0.ne']
  rw [heq]
  have hpos := div_pos hfactor ht0
  exact ⟨mul_pos_iff_of_pos_left hpos, by simpa only [mul_zero] using
    (mul_lt_mul_iff_right₀ hpos : _ * cross (C.symm p) u < _ * 0 ↔ _)⟩

private theorem other_endpoint {K C : E₂ ≃ᵃ[ℝ] P} {p q r : P} {u : E₂}
    (hends : tangentLine C u ∩ boundary K = {p, q}) (hrp : p ≠ r)
    (hrt : r ∈ tangentLine C u) (hrb : r ∈ boundary K) : r = q := by
  have hr : r ∈ tangentLine C u ∩ boundary K := ⟨hrt, hrb⟩
  rw [hends, mem_insert_iff, mem_singleton_iff] at hr
  exact hr.resolve_left hrp.symm

private theorem second_endpoint_mem {K C : E₂ ≃ᵃ[ℝ] P} {p q : P} {u : E₂}
    (hends : tangentLine C u ∩ boundary K = {p, q}) :
    q ∈ tangentLine C u ∧ q ∈ boundary K := by
  change q ∈ tangentLine C u ∩ boundary K
  rw [hends]
  simp

private theorem oriented_endpoints {o : P ≃ᵃ[ℝ] E₂} {K C : E₂ ≃ᵃ[ℝ] P}
    (hC : Positive o C) (hn : StrictlyNested K C) {p : P} (hp : p ∈ boundary K) :
    ∃ q r : P, LeftStep o K C p q ∧ RightStep o K C p r ∧
      ∀ s ∈ boundary K, TangentChord C p s → s = q ∨ s = r := by
  obtain ⟨u, v, ⟨hu, hup, hdu⟩, ⟨hv, hvp, hdv⟩, hall⟩ :=
    two_contacts (C.symm p) (exterior_norm hn hp)
  obtain ⟨q, hpq, hmidq, hendsq⟩ := contact_between_endpoints K C hn p hp u hu hup
  obtain ⟨r, hpr, hmidr, hendsr⟩ := contact_between_endpoints K C hn p hp v hv hvp
  obtain ⟨hqt, hqb⟩ := second_endpoint_mem hendsq
  obtain ⟨hrt, hrb⟩ := second_endpoint_mem hendsr
  refine ⟨q, r, ⟨hp, hqb, ⟨hpq, u, hu, hup, hqt⟩, ?_⟩,
    ⟨hp, hrb, ⟨hpr, v, hv, hvp, hrt⟩, ?_⟩, ?_⟩
  · intro c hc
    exact (side_contact_sign o hC hu hup hmidq hc).1.mpr hdu
  · intro c hc
    exact (side_contact_sign o hC hv hvp hmidr hc).2.mpr hdv
  · rintro s hsb ⟨hps, w, hw, hwp, hws⟩
    rcases hall w hw hwp with rfl | rfl
    · exact Or.inl (other_endpoint hendsq hps hws hsb)
    · exact Or.inr (other_endpoint hendsr hps hws hsb)

private theorem leftStep_incompatible_rightStep {o : P ≃ᵃ[ℝ] E₂}
    {K C : E₂ ≃ᵃ[ℝ] P} {p q : P} (hl : LeftStep o K C p q)
    (hr : RightStep o K C p q) : False :=
  (hr.2.2.2 _ (center_mem_inside C)).not_gt (hl.2.2.2 _ (center_mem_inside C))

theorem two_tangent_endpoints : Specs.GEO03.Poncelet.TwoTangentEndpoints := by
  intro V P _ _ _ K C hn p hp
  have hC : Positive C.symm C := by
    change 0 < LinearMap.det (C.trans C.symm).linear.toLinearMap
    rw [C.self_trans_symm, AffineEquiv.linear_refl, LinearEquiv.refl_toLinearMap, LinearMap.det_id]
    exact zero_lt_one
  obtain ⟨q, r, hl, hr, hall⟩ := oriented_endpoints hC hn hp
  refine ⟨q, r, fun he => leftStep_incompatible_rightStep (he ▸ hl) hr, ?_⟩
  ext s
  simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
  constructor
  · exact fun h => hall s h.1 h.2
  · rintro (rfl | rfl)
    · exact ⟨hl.2.1, hl.2.2.1⟩
    · exact ⟨hr.2.1, hr.2.2.1⟩

theorem unique_oriented_steps : Specs.GEO03.Poncelet.UniqueOrientedSteps := by
  intro V P _ _ _ o K C hC hn p hp
  obtain ⟨q, r, hl, hr, hall⟩ := oriented_endpoints hC hn hp
  refine ⟨⟨q, hl, ?_⟩, ⟨r, hr, ?_⟩⟩
  · intro s hs
    rcases hall s hs.2.1 hs.2.2.1 with he | he
    · exact he
    · exact (leftStep_incompatible_rightStep (he ▸ hs) hr).elim
  · intro s hs
    rcases hall s hs.2.1 hs.2.2.1 with he | he
    · exact (leftStep_incompatible_rightStep hl (he ▸ hs)).elim
    · exact he

private theorem sideDet_reverse (o : P ≃ᵃ[ℝ] E₂) (p q c : P) :
    sideDet o q p c = -sideDet o p q c := by
  unfold sideDet Specs.GEO03.Poncelet.sideDet
  ring

theorem leftStep_iff_rightStep_reverse (o : P ≃ᵃ[ℝ] E₂) (K C : E₂ ≃ᵃ[ℝ] P) (p q : P) :
    LeftStep o K C p q ↔ RightStep o K C q p := by
  constructor
  · rintro ⟨hp, hq, ⟨hne, u, hu, hut, hvt⟩, hs⟩
    refine ⟨hq, hp, ⟨hne.symm, u, hu, hvt, hut⟩, fun c hc => ?_⟩
    change sideDet o q p c < 0
    rw [sideDet_reverse]
    exact neg_neg_of_pos (hs c hc)
  · rintro ⟨hq, hp, ⟨hne, u, hu, hvt, hut⟩, hs⟩
    refine ⟨hp, hq, ⟨hne.symm, u, hu, hut, hvt⟩, fun c hc => ?_⟩
    have h := hs c hc
    change sideDet o q p c < 0 at h
    rw [sideDet_reverse] at h
    exact neg_lt_zero.mp h

theorem oriented_step_equiv : Specs.GEO03.Poncelet.OrientedStepEquiv := by
  classical
  intro V P _ _ _ o K C hC hn
  have hl (p : boundary K) : ∃! q, LeftStep o K C p.val q :=
    (unique_oriented_steps o K C hC hn p.val p.property).1
  have hr (p : boundary K) : ∃! q, RightStep o K C p.val q :=
    (unique_oriented_steps o K C hC hn p.val p.property).2
  let L (p : boundary K) : boundary K :=
    ⟨(hl p).exists.choose, (hl p).exists.choose_spec.2.1⟩
  let R (p : boundary K) : boundary K :=
    ⟨(hr p).exists.choose, (hr p).exists.choose_spec.2.1⟩
  have hL (p q : boundary K) : LeftStep o K C p.val q.val ↔ L p = q := by
    constructor
    · intro h
      exact Subtype.ext ((hl p).unique (hl p).exists.choose_spec h)
    · rintro rfl
      exact (hl p).exists.choose_spec
  have hR (p q : boundary K) : RightStep o K C p.val q.val ↔ R p = q := by
    constructor
    · intro h
      exact Subtype.ext ((hr p).unique (hr p).exists.choose_spec h)
    · rintro rfl
      exact (hr p).exists.choose_spec
  refine ⟨⟨L, R, ?_, ?_⟩, hL, hR, ?_, ?_⟩
  · intro p
    exact (hR _ _).mp ((leftStep_iff_rightStep_reverse o K C _ _).mp ((hL p (L p)).mpr rfl))
  · intro p
    exact (hL _ _).mp ((leftStep_iff_rightStep_reverse o K C _ _).mpr ((hR p (R p)).mpr rfl))
  · intro p hp
    exact ((hL p p).mpr hp).2.2.1.1 rfl
  · intro p hp
    exact ((hR p p).mpr hp).2.2.1.1 rfl

end JointGeometry.GEO03.Poncelet
