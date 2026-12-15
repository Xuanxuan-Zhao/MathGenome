import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.HDyadicChord
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.Coarse
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.HMorseLocalization

open Set unitInterval
open LinearAlgebraicGroups.Geometry.GeodesicSegment (subpath)

namespace Geo05

universe u

variable {X : Type u} [MetricSpace X]

private theorem slim_side {δ : ℝ} (hslim : UniformlySlim X δ) {x y z : X}
    (xy : GeodesicSegment x y) (yz : GeodesicSegment y z) (zx : GeodesicSegment z x)
    (v : I) :
    (∃ w : I, dist (xy.val v) (yz.val w) ≤ δ) ∨
    (∃ w : I, dist (xy.val v) (zx.val w) ≤ δ) := by
  let vertices : Fin 3 → X := ![x, y, z]
  let T : GeodesicTriangle X :=
    { v := vertices
      side := Fin.cases (motive := fun i => GeodesicSegment (vertices i) (vertices (i + 1)))
        xy (Fin.cases yz (Fin.cases zx (fun i => Fin.elim0 i))) }
  obtain ⟨r, hr, hdist⟩ := (hslim.2 T).2 0 (xy.val v) ⟨v, rfl⟩
  obtain ⟨⟨j, hj⟩, w, rfl⟩ := mem_iUnion.mp hr
  have hjcases : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> decide
  rcases hjcases with rfl | rfl | rfl
  · exact (hj rfl).elim
  · exact Or.inl ⟨w, hdist⟩
  · exact Or.inr ⟨w, hdist⟩

/-- Cut the chord at distance `R` from the point in both directions,
using the endpoint when the remaining length is smaller. -/
private theorem truncate_chord {x y : X} (γ : GeodesicSegment x y) (v : I)
    {R : ℝ} (hR : 0 ≤ R) (hxy : 0 < dist x y) :
    ∃ l r : I, l ≤ v ∧ v ≤ r ∧
      dist (γ.val v) (γ.val l) ≤ R ∧ dist (γ.val v) (γ.val r) ≤ R ∧
      (γ.val l = x ∨ dist (γ.val v) (γ.val l) = R) ∧
      (γ.val r = y ∨ dist (γ.val v) (γ.val r) = R) := by
  let d := dist x y
  let e := R / d
  have he : 0 ≤ e := div_nonneg hR hxy.le
  have heD : e * d = R := div_mul_cancel₀ _ hxy.ne'
  let l : I := ⟨max 0 ((v : ℝ) - e), le_max_left _ _,
    max_le (by norm_num) (by linarith [v.property.2])⟩
  let r : I := ⟨min 1 ((v : ℝ) + e), le_min zero_le_one (add_nonneg v.property.1 he),
    min_le_left _ _⟩
  have hl : l ≤ v := max_le v.property.1 (sub_le_self _ he)
  have hr : v ≤ r := le_min v.property.2 (le_add_of_nonneg_right he)
  have hdl : dist (γ.val v) (γ.val l) = ((v : ℝ) - (l : ℝ)) * d := by
    rw [γ.property]
    change |(v : ℝ) - (l : ℝ)| * d = _
    rw [abs_of_nonneg (sub_nonneg.mpr (show (l : ℝ) ≤ (v : ℝ) from hl))]
  have hdr : dist (γ.val v) (γ.val r) = ((r : ℝ) - (v : ℝ)) * d := by
    rw [γ.property]
    change |(v : ℝ) - (r : ℝ)| * d = _
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (show (v : ℝ) ≤ (r : ℝ) from hr))]
  have hleft : dist (γ.val v) (γ.val l) ≤ R ∧
      (γ.val l = x ∨ dist (γ.val v) (γ.val l) = R) := by
    by_cases h : (v : ℝ) ≤ e
    · have hl0 : l = 0 := Subtype.ext (max_eq_left (sub_nonpos.mpr h))
      refine ⟨?_, Or.inl (hl0 ▸ γ.val.source)⟩
      rw [hdl, hl0, ← heD]
      change ((v : ℝ) - 0) * d ≤ e * d
      rw [sub_zero]
      exact mul_le_mul_of_nonneg_right h hxy.le
    · have hlval : (l : ℝ) = (v : ℝ) - e := max_eq_right (sub_nonneg.mpr (le_of_not_ge h))
      have hdist : dist (γ.val v) (γ.val l) = R := by
        rw [hdl, hlval, sub_sub_cancel, heD]
      exact ⟨hdist.le, Or.inr hdist⟩
  have hright : dist (γ.val v) (γ.val r) ≤ R ∧
      (γ.val r = y ∨ dist (γ.val v) (γ.val r) = R) := by
    by_cases h : 1 ≤ (v : ℝ) + e
    · have hr1 : r = 1 := Subtype.ext (min_eq_left h)
      refine ⟨?_, Or.inl (hr1 ▸ γ.val.target)⟩
      rw [hdr, hr1, ← heD]
      change (1 - (v : ℝ)) * d ≤ e * d
      exact mul_le_mul_of_nonneg_right (by linarith only [h]) hxy.le
    · have hrval : (r : ℝ) = (v : ℝ) + e := min_eq_right (le_of_not_ge h)
      have hdist : dist (γ.val v) (γ.val r) = R := by
        rw [hdr, hrval, add_sub_cancel_left, heD]
      exact ⟨hdist.le, Or.inr hdist⟩
  exact ⟨l, r, hl, hr, hleft.1, hright.1, hleft.2, hright.2⟩

/-- A short connector from a truncated chord point to the image stays away
from the maximizing point. Endpoint connectors have length zero. -/
private theorem connector {α : Type*} (q : α → X) (hne : (range q).Nonempty) (hgeo : Geodesic X)
    {p y : X} {D : ℝ} (hD : 0 ≤ D) (hp : D = Metric.infDist p (range q))
    (hy : Metric.infDist y (range q) ≤ D) (hcut : y ∈ range q ∨ dist p y = 2 * D) :
    ∃ s : α, ∃ c : GeodesicSegment y (q s),
      dist y (q s) ≤ D + 1 ∧ ∀ w : I, D - 1 ≤ dist p (c.val w) := by
  have hsegments := SegmentLaws.geodesic_iff_normalized.mp hgeo
  rcases hcut with ⟨s, rfl⟩ | hcut
  · obtain ⟨c⟩ := hsegments (q s) (q s)
    refine ⟨s, c, by rw [dist_self]; linarith, fun w => ?_⟩
    rw [(SegmentLaws.constant_segments (q s)).2 c w]
    have := Metric.infDist_le_dist_of_mem (x := p) (mem_range_self s : q s ∈ range q)
    linarith
  · obtain ⟨_, ⟨s, rfl⟩, hs⟩ :=
      (Metric.infDist_lt_iff hne).mp (show Metric.infDist y (range q) < D + 1 by linarith)
    obtain ⟨c⟩ := hsegments y (q s)
    refine ⟨s, c, hs.le, fun w => ?_⟩
    have hlen : dist y (c.val w) ≤ dist y (q s) := by
      rw [SegmentLaws.dist_source]
      exact mul_le_of_le_one_left dist_nonneg w.property.2
    have htri := dist_triangle p (c.val w) y
    rw [dist_comm (c.val w) y, hcut] at htri
    linarith

/-- The largest distance from the chord to the image satisfies the
localization estimate when it exceeds `2 * δ + 1`. -/
theorem morseLocalization {δ L ε a b : ℝ} (hgeo : Geodesic X)
    (hslim : UniformlySlim X δ) (hab : a ≤ b) (q : Icc a b → X)
    (hq : IsQuasiIsometricEmbeddingWith L ε q)
    (γ : GeodesicSegment (q ⟨a, le_rfl, hab⟩) (q ⟨b, hab, le_rfl⟩)) :
    ∃ D : ℝ, IsGreatest (range (fun v : I => Metric.infDist (γ.val v) (range q))) D ∧
      (2 * δ + 1 < D → ∀ k : ℕ,
        L * (6 * D + 2 + ε) ≤ (2 : ℝ) ^ k → D ≤ L + ε + ((k : ℝ) + 2) * δ) := by
  let a₀ : Icc a b := ⟨a, le_rfl, hab⟩
  let b₀ : Icc a b := ⟨b, hab, le_rfl⟩
  let f : I → ℝ := fun v => Metric.infDist (γ.val v) (range q)
  have hf : Continuous f := (Metric.continuous_infDist_pt (range q)).comp γ.val.continuous
  obtain ⟨D, hmax⟩ := (isCompact_range hf).exists_isGreatest ⟨f 0, mem_range_self 0⟩
  refine ⟨D, hmax, fun hlarge k hk => ?_⟩
  obtain ⟨v, hv⟩ := hmax.1
  let p := γ.val v
  have hp : D = Metric.infDist p (range q) := hv.symm
  have hδ := hslim.1
  have hD : 0 ≤ D := by linarith
  have hne : (range q).Nonempty := ⟨q a₀, mem_range_self _⟩
  have hlength : 0 < dist (q a₀) (q b₀) := by
    have hdist := Metric.infDist_le_dist_of_mem (x := p) (mem_range_self a₀ : q a₀ ∈ range q)
    rw [← hp, dist_comm, SegmentLaws.dist_source γ v] at hdist
    have hle := mul_le_of_le_one_left (dist_nonneg (x := q a₀) (y := q b₀)) v.property.2
    linarith
  obtain ⟨l, r, hlv, hvr, hleft, hright, hleftCut, hrightCut⟩ :=
    truncate_chord γ v (R := 2 * D) (by linarith) hlength
  let y := γ.val l
  let z := γ.val r
  have hy : y ∈ range q ∨ dist p y = 2 * D :=
    hleftCut.imp (fun h => ⟨a₀, h.symm⟩) id
  have hz : z ∈ range q ∨ dist p z = 2 * D :=
    hrightCut.imp (fun h => ⟨b₀, h.symm⟩) id
  obtain ⟨s, ys, hys, hysFar⟩ :=
    connector q hne hgeo hD hp (hmax.2 (mem_range_self l)) hy
  obtain ⟨t, zt, hzt, hztFar⟩ :=
    connector q hne hgeo hD hp (hmax.2 (mem_range_self r)) hz
  have hsegments := SegmentLaws.geodesic_iff_normalized.mp hgeo
  obtain ⟨ty⟩ := hsegments (q t) y
  obtain ⟨st⟩ := hsegments (q s) (q t)
  -- Slimness across the two triangles in the quadrilateral leaves only
  -- the side from q s to q t, since both connectors avoid the point p.
  have hchord : ∃ w : I, dist p (st.val w) ≤ 2 * δ := by
    let lr := subpath γ l r
    obtain ⟨w, hw⟩ : ∃ w : I, v = Icc.convexComb l r w := ⟨_, Icc.eq_convexComb hlv hvr⟩
    have hpw : lr.val w = p := (SegmentLaws.subpath_apply γ l r w).trans (congrArg γ.val hw.symm)
    rcases slim_side hslim lr zt ty w with ⟨u, hu⟩ | ⟨u, hu⟩
    · rw [hpw] at hu
      linarith only [hztFar u, hu, hlarge, hδ]
    · rw [hpw] at hu
      have hnear (x : X) (hx : dist (ty.val u) x ≤ δ) : dist p x ≤ 2 * δ :=
        (dist_triangle p (ty.val u) x).trans (by linarith only [hu, hx])
      rcases slim_side hslim ty ys st u with ⟨i, hi⟩ | ⟨i, hi⟩
      · linarith only [hnear _ hi, hysFar i, hlarge]
      · exact ⟨i, hnear _ hi⟩
  have hyt : dist y (q t) ≤ dist y p + dist p z + dist z (q t) :=
    (dist_triangle y z (q t)).trans (add_le_add_left (dist_triangle y p z) _)
  have hst : dist (q s) (q t) ≤ 6 * D + 2 := by
    have htri := dist_triangle (q s) y (q t)
    rw [dist_comm (q s) y] at htri
    rw [dist_comm y p] at hyt
    linarith only [htri, hyt, hys, hzt, hleft, hright]
  rcases hq with ⟨hL, hε, hq⟩
  have hLpos : 0 < L := zero_lt_one.trans_le hL
  have hlo := (hq s t).1
  change L⁻¹ * |(s : ℝ) - (t : ℝ)| - ε ≤ dist (q s) (q t) at hlo
  have hwidth : |(s : ℝ) - (t : ℝ)| ≤ L * (6 * D + 2 + ε) := by
    have hscaled := mul_le_mul_of_nonneg_left
      (show L⁻¹ * |(s : ℝ) - (t : ℝ)| ≤ 6 * D + 2 + ε by linarith only [hlo, hst])
      hLpos.le
    simpa only [← mul_assoc, mul_inv_cancel₀ hLpos.ne', one_mul] using hscaled
  obtain ⟨w, hw⟩ := hchord
  obtain ⟨i, _, hi⟩ := dyadicChord hgeo hslim hL hε q (fun s t => (hq s t).2)
    k s t (hwidth.trans hk) st w
  have hdist := dist_triangle p (st.val w) (q i)
  have hinf := Metric.infDist_le_dist_of_mem (x := p) (mem_range_self i : q i ∈ range q)
  rw [← hp] at hinf
  rw [add_mul]
  linarith only [hdist, hinf, hw, hi]

end Geo05
