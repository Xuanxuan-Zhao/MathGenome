import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.KGerms
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.KSmallScale
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.KRescaling

set_option autoImplicit false

open Filter Set
open scoped Topology

namespace Geo05.KRescaling

universe u

variable {X : Type u} [MetricSpace X] {p : X}

private theorem tendsto_mul_radius (r : ℝ) :
    Tendsto (fun h : ℝ => h * r) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  simpa only [id_eq, zero_mul] using
    (show Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0) from nhdsWithin_le_nhds).mul_const r

private theorem tendsto_mul_radius_right {r : ℝ} (hr : 0 < r) :
    Tendsto (fun h : ℝ => h * r) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_mul_radius r, ?_⟩
  filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with h hh
  exact mul_pos hh hr

private theorem point_zero (a : GermRepresentative p) : a.point 0 = p :=
  dist_eq_zero.mp (a.dist_point_base ⟨le_rfl, a.length_pos.le⟩)

private theorem tendsto_rescaled_dist_base (a : GermRepresentative p) {r : ℝ}
    (hr : 0 ≤ r) :
    Tendsto (fun h : ℝ => h⁻¹ * dist (a.point (h * r)) p)
      (𝓝[>] (0 : ℝ)) (𝓝 r) := by
  apply tendsto_const_nhds.congr'
  have hupper : ∀ᶠ h : ℝ in 𝓝[>] (0 : ℝ), h * r < a.length :=
    (tendsto_mul_radius r).eventually (eventually_lt_nhds a.length_pos)
  filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0), hupper] with h hh hlt
  have hp : 0 < h := hh
  rw [a.dist_point_base ⟨mul_nonneg hp.le hr, hlt.le⟩, ← mul_assoc,
    inv_mul_cancel₀ hp.ne', one_mul]

/-- At fixed nonnegative radii the rescaled ambient distance tends to the
chord determined by the joint comparison-angle limit. -/
theorem tendstoRescaledDistance {k θ : ℝ} (a b : GermRepresentative p) {r s : ℝ}
    (hθ : HasHingeAngle k a b θ) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    Tendsto (fun h : ℝ => h⁻¹ * dist (a.point (h * r)) (b.point (h * s)))
      (𝓝[>] (0 : ℝ)) (𝓝 (KChord.chord r s θ)) := by
  rcases hr.eq_or_lt with rfl | hr
  · simpa only [mul_zero, point_zero, KChord.chord_zero_left s θ hs,
      dist_comm p] using tendsto_rescaled_dist_base b hs
  rcases hs.eq_or_lt with rfl | hs
  · simpa only [mul_zero, point_zero, KChord.chord_zero_right r θ hr.le] using
      tendsto_rescaled_dist_base a hr.le
  let u (h : ℝ) := h⁻¹ * dist (a.point (h * r)) (b.point (h * s))
  have hpair : Tendsto (fun h : ℝ => (h * r, h * s))
      (𝓝[>] (0 : ℝ)) positiveArclengthPairs :=
    (tendsto_mul_radius_right hr).prodMk (tendsto_mul_radius_right hs)
  have hcancel : ∀ᶠ h : ℝ in 𝓝[>] (0 : ℝ),
      h * u h = dist (a.point (h * r)) (b.point (h * s)) := by
    filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with h hh
    have hp : 0 < h := hh
    change h * (h⁻¹ * _) = _
    rw [← mul_assoc, mul_inv_cancel₀ hp.ne', one_mul]
  apply KSmallScale.tendstoOppositeLength (u := u) hr hs
  · filter_upwards [hpair.eventually (eventually_admissible_hingeComparisonAngle k a b),
      hcancel] with h ha hc
    rw [hc]
    exact ha.2.2.1
  · apply (hθ.comp hpair).congr'
    filter_upwards [hcancel] with h hc
    rw [hc]
    rfl

/-- The chord inequality is the limit of the ambient triangle inequalities. -/
theorem chordTriangle {k θab θbc θac : ℝ} (a b c : GermRepresentative p) {r s t : ℝ}
    (hab : HasHingeAngle k a b θab) (hbc : HasHingeAngle k b c θbc)
    (hac : HasHingeAngle k a c θac) (hr : 0 ≤ r) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    KChord.chord r t θac ≤ KChord.chord r s θab + KChord.chord s t θbc := by
  apply le_of_tendsto_of_tendsto (tendstoRescaledDistance a c hac hr ht)
    ((tendstoRescaledDistance a b hab hr hs).add (tendstoRescaledDistance b c hbc hs ht))
  filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with h hh
  have hp : 0 < h := hh
  change h⁻¹ * dist (a.point (h * r)) (c.point (h * t)) ≤
    h⁻¹ * dist (a.point (h * r)) (b.point (h * s)) +
      h⁻¹ * dist (b.point (h * s)) (c.point (h * t))
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (dist_triangle _ _ _) (inv_nonneg.mpr hp.le)

end Geo05.KRescaling
