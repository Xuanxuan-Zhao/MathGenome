import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.D02_04
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.D02_A02
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GPolarMinimum
import Batteries.Tactic.OpenPrivate

noncomputable section
open MeasureTheory Set Metric
namespace A056.Geometry
open private interval_neg from MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.D02_A02

variable {n : ℕ} [NeZero n]

private lemma centeredBody (K : ConvexBody (E n))
    (hi : (interior (K : Set (E n))).Nonempty) :
    let C := (K : Set (E n))
    ∃ L : ConvexBody (E n), (L : Set (E n)) = (fun x => x - santaloPoint C) '' C ∧
      (0 : E n) ∈ interior (L : Set (E n)) ∧ santaloPoint (L : Set (E n)) = 0 ∧
      volume (L : Set (E n)) = volume C := by
  intro C
  let s := santaloPoint C
  let e := Homeomorph.subRight s
  have hz : (0 : E n) ∈ interior (e '' C) := by
    rw [← e.image_interior]
    exact ⟨s, (santaloPoint_minimum K hi).1, sub_self s⟩
  have hv : Convex ℝ (e '' C) := by
    change Convex ℝ ((fun x => x - s) '' C)
    simpa only [C, sub_eq_add_neg, add_comm] using K.convex.translate (-s)
  refine ⟨⟨_, hv, K.isCompact.image e.continuous, ⟨0, interior_subset hz⟩⟩, rfl, hz, ?_, ?_⟩
  · change santaloPoint ((fun x => x - s) '' C) = 0
    simpa only [LinearEquiv.refl_apply, sub_eq_add_neg, s, C, add_neg_cancel]
      using santaloPoint_affine K hi (LinearEquiv.refl ℝ _) (-s)
  · have h : MeasurePreserving e volume volume := measurePreserving_sub_right volume s
    change volume (e '' C) = volume C
    calc
      _ = (volume.map e) (e '' C) := by rw [h.map_eq]
      _ = _ := by rw [e.measurableEmbedding.map_apply, e.injective.preimage_image]

private lemma unit_center : santaloPoint (unitBody (E n) : Set (E n)) = 0 := by
  let B := unitBody (E n)
  have hi : (interior (B : Set (E n))).Nonempty := by
    change (interior (closedBall (0 : E n) 1)).Nonempty
    rw [interior_closedBall _ one_ne_zero]
    exact ⟨0, mem_ball_self zero_lt_one⟩
  have flip (x : E n) (hx : x ∈ B) : -x ∈ B := by
    change -x ∈ closedBall (0 : E n) 1
    change x ∈ closedBall (0 : E n) 1 at hx
    simpa [mem_closedBall] using hx
  have e : (fun x => LinearEquiv.neg ℝ x + (0 : E n)) '' (B : Set (E n)) = B := by
    change (fun x => -x + 0) '' (B : Set (E n)) = _
    simp only [add_zero]
    exact Subset.antisymm (image_subset_iff.mpr flip) fun x hx => ⟨-x, flip x hx, neg_neg x⟩
  have h := santaloPoint_affine B hi (LinearEquiv.neg ℝ) 0
  rw [e, add_zero] at h
  ext i
  apply eq_zero_of_neg_eq
  exact congrArg (fun x : E n => x i) h.symm

private lemma centered_iff (C : Set (E n)) :
    IsCenteredEllipsoid ((fun x => x - santaloPoint C) '' C) ↔ IsEllipsoid C := by
  let B := unitBody (E n)
  constructor
  · rintro ⟨T,hT⟩
    refine ⟨santaloPoint C,T,?_⟩
    change C = ((fun x => santaloPoint C + x) ∘ T) '' _
    rw [image_comp, ← hT, image_image]
    simp
  · rintro ⟨b,T,hT⟩
    have hi : (interior (B : Set (E n))).Nonempty := by
      change (interior (closedBall (0 : E n) 1)).Nonempty
      rw [interior_closedBall _ one_ne_zero]
      exact ⟨0, mem_ball_self zero_lt_one⟩
    have hs : santaloPoint C = b := by
      rw [hT]
      simpa only [B, unit_center, map_zero, zero_add, add_zero, add_comm] using santaloPoint_affine B hi T b
    refine ⟨T, ?_⟩
    rw [hs, hT, image_image]
    simp

theorem santaloProduct : santaloProductSpec := by
  intro n hn K C hi s L
  let : NeZero n := ⟨by omega⟩
  obtain ⟨hs,hm⟩ := santaloPoint_minimum K hi
  refine ⟨hs, hm, fun z hz => (hm z hz).symm.trans (polarVolume_min_iff_centroid K hz),
    santaloPoint_affine K hi, ?_⟩
  obtain ⟨D,hd,hz,he,hv⟩ := centeredBody K hi
  have h := minimizingPolarProduct hn D hz
    (((santaloPoint_minimum D ⟨0,hz⟩).2 0 hz).mpr he.symm)
  change (D : Set (E n)) = L at hd
  change volume (D : Set (E n)) = volume C at hv
  rw [hv, hd] at h
  exact ⟨h.1, h.2.trans (centered_iff C)⟩

private def coord : E 1 ≃ₗᵢ[ℝ] ℝ :=
  ((stdOrthonormalBasis ℝ ℝ).reindex (finCongr (by simp))).repr.symm

private lemma length_ball (x : E 1) (r : ℝ) :
    volume (closedBall x r) = ENNReal.ofReal (2 * r) := by
  have e : coord '' closedBall x r = closedBall (coord x) r :=
    coord.toIsometryEquiv.image_closedBall x r
  rw [← Real.volume_closedBall (coord x) r, ← e]
  conv_rhs => lhs; rw [← coord.measurePreserving.map_eq]
  have emb : MeasurableEmbedding coord := coord.toHomeomorph.measurableEmbedding
  rw [emb.map_apply, coord.injective.preimage_image]

private lemma interval_ball (D : ConvexBody (E 1))
    (hz : (0 : E 1) ∈ interior (D : Set (E 1))) (he : santaloPoint (D : Set (E 1)) = 0) :
    ∃ r : ℝ, 0 < r ∧ (D : Set (E 1)) = closedBall 0 r := by
  obtain ⟨a,ha,hm⟩ := D.isCompact.exists_isMaxOn D.nonempty coord.continuous.continuousOn
  have hn := interval_neg D ⟨0,hz⟩ he
  let r := coord a
  have h (x : E 1) : x ∈ D ↔ coord x ∈ Icc (-r) r := by
    constructor
    · intro hx
      have hneg := isMaxOn_iff.mp hm (-x) (hn x hx)
      rw [map_neg] at hneg
      exact ⟨neg_le.mp hneg, isMaxOn_iff.mp hm x hx⟩
    · intro hx
      have lo : -r ∈ coord '' (D : Set (E 1)) := ⟨-a, hn a ha, map_neg coord a⟩
      have hi : r ∈ coord '' (D : Set (E 1)) := ⟨a, ha, rfl⟩
      rw [← segment_eq_Icc (hx.1.trans hx.2)] at hx
      obtain ⟨y,hy,hyx⟩ := (D.convex.linear_image coord.toLinearEquiv.toLinearMap).segment_subset lo hi hx
      exact coord.injective hyx ▸ hy
  have hb : (D : Set (E 1)) = closedBall 0 r := by
    ext x
    rw [mem_closedBall, dist_zero_right, ← coord.norm_map x, Real.norm_eq_abs, abs_le]
    exact h x
  rw [hb, interior_closedBall', mem_ball, dist_self] at hz
  exact ⟨r,hz,hb⟩

theorem santaloInterval : santaloIntervalSpec := by
  intro K C hi s L
  obtain ⟨D,hd,hz,he,hv⟩ := centeredBody K hi
  obtain ⟨r,hr,hb⟩ := interval_ball D hz he
  have hl : L = closedBall 0 r := hd.symm.trans hb
  have hc : C = closedBall s r := by
    ext x
    rw [mem_closedBall, dist_eq_norm]
    change x ∈ C ↔ x - s ∈ {y | ‖y‖ ≤ r}
    have e : {y : E 1 | ‖y‖ ≤ r} = closedBall 0 r := by ext; simp [mem_closedBall]
    rw [e, ← hl]
    refine ⟨fun hx => ⟨x,hx,rfl⟩, ?_⟩
    rintro ⟨y,hy,h⟩
    have hyx : y = x := sub_left_injective h
    exact hyx ▸ hy
  obtain ⟨lo,up⟩ := diamondPolar_bounds (K := L) hr le_rfl hl.ge hl.le
  have hp := Subset.antisymm up lo
  refine ⟨r,hr,hc,hl,hp,?_,?_⟩
  · rw [hc,hp,length_ball,length_ball, ← ENNReal.ofReal_mul (by positivity),
      mul_mul_mul_comm, mul_inv_cancel₀ hr.ne', mul_one]
    norm_num
  · change volume (closedBall (0 : E 1) 1) ^ 2 = 4
    rw [length_ball]
    norm_num

end A056.Geometry
