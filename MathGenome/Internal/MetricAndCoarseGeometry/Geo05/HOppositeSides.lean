import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.HShortBridge
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.HOppositeSides
import Batteries.Tactic.OpenPrivate

open Set unitInterval

namespace Geo05

open LinearAlgebraicGroups.Geometry.GeodesicSegment (subpath reverse)
open private chosenTriangle close_to_other_segments from MathGenome.Internal.MetricAndCoarseGeometry.Geo05.HShortBridge

variable {X : Type*} [MetricSpace X]

private theorem next_ne (i : Fin 3) : i + 1 ≠ i := by
  fin_cases i <;> decide

private theorem previous_ne (i : Fin 3) : i + 2 ≠ i := by
  fin_cases i <;> decide

private theorem next_end (i : Fin 3) : i + 1 + 1 = i + 2 := by
  rw [add_assoc]
  rfl

private theorem previous_end (i : Fin 3) : i + 2 + 1 = i := by
  fin_cases i <;> decide

private theorem mem_otherSides {T : GeodesicTriangle X} {i : Fin 3} {q : X} :
    q ∈ otherTriangleSides T i ↔
      q ∈ triangleSide T (i + 1) ∨ q ∈ triangleSide T (i + 2) := by
  constructor
  · intro h
    obtain ⟨⟨j, hj⟩, hq⟩ := mem_iUnion.mp h
    have hlabels : j = i + 1 ∨ j = i + 2 := by
      fin_cases i <;> fin_cases j <;> (first | decide | exact (hj rfl).elim)
    rcases hlabels with rfl | rfl
    · exact Or.inl hq
    · exact Or.inr hq
  · rintro (h | h)
    · exact mem_iUnion.mpr ⟨⟨i + 1, next_ne i⟩, h⟩
    · exact mem_iUnion.mpr ⟨⟨i + 2, previous_ne i⟩, h⟩

private def restrictSegment {a b u v : X} (ab : GeodesicSegment a b) {s t : I}
    (hs : ab.val s = u) (ht : ab.val t = v) : GeodesicSegment u v :=
  hs ▸ ht ▸ subpath ab s t

private theorem restrictSegment_apply {a b u v : X} (ab : GeodesicSegment a b) {s t : I}
    (hs : ab.val s = u) (ht : ab.val t = v) (r : I) :
    (restrictSegment ab hs ht).val r = ab.val (Icc.convexComb s t r) := by
  cases hs
  cases ht
  exact SegmentLaws.subpath_apply ab s t r

private theorem dist_add_on_segment {a b : X} (ab : GeodesicSegment a b) (t : I) :
    dist a (ab.val t) + dist (ab.val t) b = dist a b := by
  rw [SegmentLaws.dist_source, SegmentLaws.dist_target]
  ring

private theorem perimeter_cyclic (T : GeodesicTriangle X) (i : Fin 3) :
    SegmentSpec.GeodesicTriangle.perimeter T = dist (T.v i) (T.v (i + 1)) + dist (T.v (i + 1)) (T.v (i + 2)) +
      dist (T.v (i + 2)) (T.v i) := by
  change (∑ j : Fin 3, dist (T.v j) (T.v (j + 1))) = _
  rw [Fin.sum_univ_three]
  fin_cases i
  · rfl
  · change dist (T.v 0) (T.v 1) + dist (T.v 1) (T.v 2) + dist (T.v 2) (T.v 0) =
      dist (T.v 1) (T.v 2) + dist (T.v 2) (T.v 0) + dist (T.v 0) (T.v 1)
    ring
  · change dist (T.v 0) (T.v 1) + dist (T.v 1) (T.v 2) + dist (T.v 2) (T.v 0) =
      dist (T.v 2) (T.v 0) + dist (T.v 0) (T.v 1) + dist (T.v 1) (T.v 2)
    ring

private theorem perimeter_of_opposite_points {a b c w y : X}
    (hw : dist b w + dist w c = dist b c)
    (hy : dist c y + dist y a = dist c a) :
    dist w y + dist y c + dist c w ≤ dist a b + dist b c + dist c a := by
  have h : dist w y ≤ dist w b + (dist b a + dist a y) :=
    (dist_triangle w b y).trans (add_le_add le_rfl (dist_triangle b a y))
  rw [dist_comm w b, dist_comm b a, dist_comm a y] at h
  rw [dist_comm y c, dist_comm c w]
  linarith only [h, hw, hy]

/-- The small-perimeter comparison forces the bridge onto opposite comparison sides. -/
theorem exists_oppositeSidesBridge : HOppositeSidesSpec.exists_oppositeSidesBridge := by
  intro X _ _ hgeo T i x y ell hell hx hy hslim hinf hxy hsmall
  have lower {q : X} (hq : q ∈ otherTriangleSides T i) : ell ≤ dist x q :=
    hinf ▸ Metric.infDist_le_dist_of_mem hq
  let d : I := ⟨1 / 3, by norm_num, by norm_num⟩
  obtain ⟨xy⟩ := geodesic_iff_normalized.mp hgeo x y
  let z := xy.val d
  have hxz : dist x z = ell / 3 := by
    rw [SegmentLaws.dist_source, hxy]
    change (1 / 3 : ℝ) * ell = ell / 3
    ring
  obtain ⟨w, hw, hwx, hwz, zw, v, hv⟩ :=
    exists_shortBridge hgeo T i x y ell hell hx hy hslim hinf hxy hsmall xy d hxz
  let zy := restrictSegment xy (s := d) (t := 1) (rfl : xy.val d = z) xy.val.target
  have hzy : dist z y = 2 * ell / 3 := by
    rw [SegmentLaws.dist_target, hxy]
    change (1 - (1 / 3 : ℝ)) * ell = 2 * ell / 3
    ring
  have hper : dist z w + dist w y + dist y z ≤ 14 * ell / 3 := by
    rw [dist_comm z w, dist_comm y z]
    linarith only [hwz, hzy, dist_triangle w z y]
  have close (wy : GeodesicSegment w y) :
      ∃ r : I, dist x (wy.val r) ≤ 10 * (1 / 100 : ℝ) * ell := by
    obtain ⟨q, hq, hsides⟩ :=
      close_to_other_segments zw wy zy v hper (hsmall _ (by linarith))
    have hxq : dist x q ≤ 10 * (1 / 100 : ℝ) * ell := by
      linarith only [hq, hv, dist_triangle x (zw.val v) q]
    rcases hsides with ⟨r, rfl⟩ | ⟨r, rfl⟩
    · exact ⟨r, hxq⟩
    · rw [restrictSegment_apply, SegmentLaws.dist_source, hxy] at hxq
      have hparam : (d : ℝ) ≤ (Icc.convexComb d 1 r : ℝ) := by
        rw [Icc.coe_convexComb]
        change (d : ℝ) ≤ (1 - (r : ℝ)) * (d : ℝ) + (r : ℝ) * 1
        nlinarith only [mul_nonneg r.property.1
          (sub_nonneg.mpr d.property.2)]
      have hdist := mul_le_mul_of_nonneg_right hparam (show 0 ≤ ell by linarith)
      change (1 / 3 : ℝ) * ell ≤ _ at hdist
      exfalso
      linarith only [hxq, hdist, hell]
  have noCommon (j : Fin 3) (hj : j ≠ i) :
      ¬ (w ∈ triangleSide T j ∧ y ∈ triangleSide T j) := by
    rintro ⟨⟨p, hp⟩, ⟨q, hq⟩⟩
    obtain ⟨r, hr⟩ := close (restrictSegment (T.side j) hp hq)
    rw [restrictSegment_apply] at hr
    have hmem : (T.side j).val (Icc.convexComb p q r) ∈ otherTriangleSides T i :=
      mem_iUnion.mpr ⟨⟨j, hj⟩, ⟨_, rfl⟩⟩
    linarith only [lower hmem, hr, hell]
  obtain ⟨wy⟩ := geodesic_iff_normalized.mp hgeo w y
  obtain ⟨r, hr⟩ := close wy
  have hwy : dist w y ≤ 7 * ell / 3 := by
    linarith only [dist_triangle w x y, hwx, hxy]
  let c := T.v (i + 2)
  have hbc : (T.side (i + 1)).val 1 = c := by
    exact (T.side (i + 1)).val.target.trans (congrArg T.v (next_end i))
  have hca : (T.side (i + 2)).val 0 = c := (T.side (i + 2)).val.source
  have tailData :
      ∃ (wc : GeodesicSegment w c) (yc : GeodesicSegment y c),
        dist w y + dist y c + dist c w ≤ T.perimeter ∧
        ∃ p q : I,
          ((w = (T.side (i + 1)).val p ∧ y = (T.side (i + 2)).val q ∧
            (∀ t : I, yc.val t = (T.side (i + 2)).val (Icc.convexComb q 0 t)) ∧
            (∀ t : I, wc.val t = (T.side (i + 1)).val (Icc.convexComb p 1 t))) ∨
           (w = (T.side (i + 2)).val p ∧ y = (T.side (i + 1)).val q ∧
            (∀ t : I, yc.val t = (T.side (i + 1)).val (Icc.convexComb q 1 t)) ∧
            (∀ t : I, wc.val t = (T.side (i + 2)).val (Icc.convexComb p 0 t)))) := by
    have sumNext (t : I) :
        dist (T.v (i + 1)) ((T.side (i + 1)).val t) +
          dist ((T.side (i + 1)).val t) c = dist (T.v (i + 1)) c := by
      simpa only [next_end] using
        dist_add_on_segment (T.side (i + 1)) t
    have sumPrevious (t : I) :
        dist c ((T.side (i + 2)).val t) +
          dist ((T.side (i + 2)).val t) (T.v i) = dist c (T.v i) := by
      simpa only [previous_end] using dist_add_on_segment (T.side (i + 2)) t
    rw [perimeter_cyclic T i]
    rcases mem_otherSides.mp hw with ⟨p, hp⟩ | ⟨p, hp⟩
    · have hy' := (mem_otherSides.mp hy).resolve_left
        (fun h => noCommon (i + 1) (next_ne i) ⟨⟨p, hp⟩, h⟩)
      obtain ⟨q, hq⟩ := hy'
      refine ⟨restrictSegment _ hp hbc, restrictSegment _ hq hca, ?_, p, q,
        Or.inl ⟨hp.symm, hq.symm, restrictSegment_apply _ hq hca,
          restrictSegment_apply _ hp hbc⟩⟩
      exact perimeter_of_opposite_points
        (by rw [← hp]; exact sumNext p) (by rw [← hq]; exact sumPrevious q)
    · have hy' := (mem_otherSides.mp hy).resolve_right
        (fun h => noCommon (i + 2) (previous_ne i) ⟨⟨p, hp⟩, h⟩)
      obtain ⟨q, hq⟩ := hy'
      refine ⟨restrictSegment _ hp hca, restrictSegment _ hq hbc, ?_, p, q,
        Or.inr ⟨hp.symm, hq.symm, restrictSegment_apply _ hq hbc,
          restrictSegment_apply _ hp hca⟩⟩
      have h := perimeter_of_opposite_points
        (w := y) (y := w) (by rw [← hq]; exact sumNext q) (by rw [← hp]; exact sumPrevious p)
      rw [dist_comm y w, dist_comm w c, dist_comm c y] at h
      linarith only [h]
  obtain ⟨wc, yc, hP, p, q, htails⟩ := tailData
  let S := chosenTriangle wy yc wc
  refine ⟨S, r, rfl, rfl, hwy, hr, ?_, ?_, noCommon, p, q, ?_⟩
  · rw [perimeter_cyclic S 0]
    exact hP
  · intro u hu
    rcases mem_otherSides.mp hu with ⟨t, ht⟩ | ⟨t, ht⟩
    · change yc.val t = u at ht
      rcases htails with ⟨_, _, hyc, _⟩ | ⟨_, _, hyc, _⟩
      · exact mem_otherSides.mpr (Or.inr ⟨_, (hyc t).symm.trans ht⟩)
      · exact mem_otherSides.mpr (Or.inl ⟨_, (hyc t).symm.trans ht⟩)
    · change (reverse wc).val t = u at ht
      rw [SegmentLaws.reverse_apply] at ht
      rcases htails with ⟨_, _, _, hwc⟩ | ⟨_, _, _, hwc⟩
      · exact mem_otherSides.mpr (Or.inl ⟨_, (hwc (σ t)).symm.trans ht⟩)
      · exact mem_otherSides.mpr (Or.inr ⟨_, (hwc (σ t)).symm.trans ht⟩)
  · rcases htails with ⟨hp, hq, hyc, hwc⟩ | ⟨hp, hq, hyc, hwc⟩
    · exact Or.inl ⟨hp, hq, hyc, fun t => (SegmentLaws.reverse_apply wc t).trans (hwc (σ t))⟩
    · exact Or.inr ⟨hp, hq, hyc, fun t => (SegmentLaws.reverse_apply wc t).trans (hwc (σ t))⟩

end Geo05
