import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.HSlimExtrema
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.SegmentLaws

/-! Short-side localization for the perimeter slimness function. -/

open Set unitInterval
open LinearAlgebraicGroups.Geometry.GeodesicSegment (reverse subpath)

namespace Geo05

universe u

variable {X : Type u} [MetricSpace X]

private abbrev segmentImage {a b : X} (g : GeodesicSegment a b) : Set X :=
  range (fun t : I => g.val t)

private theorem segmentImage_reverse {a b : X} (g : GeodesicSegment a b) :
    segmentImage (reverse g) = segmentImage g := by
  ext x
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨σ t, (SegmentLaws.reverse_apply g t).symm⟩
  · rintro ⟨t, rfl⟩
    refine ⟨σ t, ?_⟩
    change (reverse g).val (σ t) = g.val t
    rw [SegmentLaws.reverse_apply, symm_symm]

private theorem initialSegment {a b : X} (g : GeodesicSegment a b) (t : I) :
    ∃ f : GeodesicSegment a (g.val t), segmentImage f ⊆ segmentImage g := by
  let s := subpath g 0 t
  let f : GeodesicSegment a (g.val t) := ⟨s.val.cast g.val.source.symm rfl, by
    intro v w
    exact (s.property v w).trans (congrArg (fun x => dist v w * dist x (g.val t)) g.val.source)⟩
  refine ⟨f, ?_⟩
  rintro _ ⟨v, rfl⟩
  exact ⟨Icc.convexComb 0 t v, rfl⟩

private theorem dist_source_le {a b : X} (g : GeodesicSegment a b) {p : X}
    (hp : p ∈ segmentImage g) : dist a p ≤ dist a b := by
  obtain ⟨t, rfl⟩ := hp
  rw [SegmentLaws.dist_source]
  exact mul_le_of_le_one_left dist_nonneg t.property.2

private theorem dist_add_dist_eq_of_mem_segment {a b : X} (g : GeodesicSegment a b)
    {p : X} (hp : p ∈ segmentImage g) : dist a p + dist p b = dist a b := by
  obtain ⟨t, rfl⟩ := hp
  rw [SegmentLaws.dist_source, SegmentLaws.dist_target]
  ring

private theorem exists_mem_segment_at_dist {a b : X} (g : GeodesicSegment a b)
    {r : ℝ} (hr : 0 < r) (hrb : r ≤ dist a b) :
    ∃ t : I, dist a (g.val t) = r := by
  have hd : 0 < dist a b := hr.trans_le hrb
  let t : I := ⟨r / dist a b, div_nonneg hr.le hd.le, (div_le_one hd).mpr hrb⟩
  exact ⟨t, (SegmentLaws.dist_source g t).trans (div_mul_cancel₀ _ hd.ne')⟩

private theorem otherSides_eq (T : GeodesicTriangle X) (i : Fin 3) :
    otherTriangleSides T i = triangleSide T (i + 1) ∪ triangleSide T (i + 2) := by
  have h₁ : i + 1 ≠ i := by fin_cases i <;> decide
  have h₂ : i + 2 ≠ i := by fin_cases i <;> decide
  have hnext (j : Fin 3) (hj : j ≠ i) : j = i + 1 ∨ j = i + 2 := by
    fin_cases i <;> fin_cases j <;> first | exact (hj rfl).elim | decide
  ext p
  change (p ∈ ⋃ j : {j : Fin 3 // j ≠ i}, triangleSide T j.val) ↔ _
  rw [mem_iUnion]
  constructor
  · rintro ⟨⟨j, hj⟩, hp⟩
    rcases hnext j hj with rfl | rfl
    · exact Or.inl hp
    · exact Or.inr hp
  · rintro (hp | hp)
    · exact ⟨⟨i + 1, h₁⟩, hp⟩
    · exact ⟨⟨i + 2, h₂⟩, hp⟩

private def labelledTriangle {a b c : X} (ab : GeodesicSegment a b)
    (bc : GeodesicSegment b c) (ca : GeodesicSegment c a) : GeodesicTriangle X where
  v := ![a, b, c]
  side i := by
    refine Fin.cases ?_ (fun j => ?_) i
    · exact ab
    · refine Fin.cases ?_ (fun k => ?_) j
      · exact bc
      · have hk : k = 0 := Subsingleton.elim _ _
        subst k
        exact ca

private theorem near_other_segments {a b c : X} (ab : GeodesicSegment a b)
    (bc : GeodesicSegment b c) (ca : GeodesicSegment c a)
    {p : X} (hp : p ∈ segmentImage ab) {bound : ℝ}
    (hper : dist a b + dist b c + dist c a ≤ bound) :
    ∃ q ∈ segmentImage bc ∪ segmentImage ca, dist p q ≤ slimnessFunction X bound := by
  let T := labelledTriangle ab bc ca
  have hperT : T.perimeter ≤ bound := by
    change (∑ j : Fin 3, dist (T.v j) (T.v (j + 1))) ≤ bound
    rw [Fin.sum_univ_three]
    exact hper
  have hT := (slimTriangle_iff_triangleSlimness_le T _).mpr
    (triangleSlimness_le_slimnessFunction T bound hperT)
  obtain ⟨q, hq, hd⟩ := hT.2 0 p hp
  change q ∈ otherTriangleSides T 0 at hq
  rw [otherSides_eq] at hq
  exact ⟨q, hq, hd⟩

private theorem shortSide_of_long_side (hgeo : Geodesic X)
    {a b c : X} (ab : GeodesicSegment a b) (ac : GeodesicSegment a c)
    (bc : GeodesicSegment b c) {α scale : ℝ} (hα : 0 < α) (hscale : 0 < scale)
    (hab : dist a b ≤ α * scale) (hac : (α + 1) * scale + 2 ≤ dist a c)
    (hnear : ∀ q ∈ segmentImage ac, ∃ r ∈ segmentImage ab ∪ segmentImage bc,
      dist q r ≤ scale + 1)
    {p : X} (hp : p ∈ segmentImage ab) :
    ∃ w ∈ segmentImage ac ∪ segmentImage bc,
      dist p w ≤ slimnessFunction X ((4 * α + 4) * scale + 6) +
        slimnessFunction X ((2 * α + 4) * scale + 6) := by
  let _ : Nonempty X := ⟨a⟩
  let bound₁ := (4 * α + 4) * scale + 6
  let bound₂ := (2 * α + 4) * scale + 6
  let B₁ := slimnessFunction X bound₁
  let B₂ := slimnessFunction X bound₂
  have hB₂ : 0 ≤ B₂ := (slimnessFunction_bounds bound₂ (by dsimp [bound₂]; positivity)).1
  obtain ⟨t, hq⟩ := exists_mem_segment_at_dist ac (by positivity) hac
  let q := ac.val t
  change dist a q = _ at hq
  obtain ⟨r, hr, hqr⟩ := hnear q ⟨t, rfl⟩
  have hrbc : r ∈ segmentImage bc := by
    rcases hr with hrab | hrbc
    · have har := dist_source_le ab hrab
      have htri := dist_triangle a r q
      rw [dist_comm r q] at htri
      linarith only [har, hab, htri, hq, hqr]
    · exact hrbc
  obtain ⟨tr, rfl⟩ := hrbc
  let r := bc.val tr
  change dist q r ≤ scale + 1 at hqr
  obtain ⟨bToR, hbToR⟩ := initialSegment bc tr
  obtain ⟨aToQ, haToQ⟩ := initialSegment ac t
  have hex := SegmentLaws.geodesic_iff_normalized.mp hgeo
  obtain ⟨rToA⟩ := hex r a
  obtain ⟨qToR⟩ := hex q r
  have har : dist r a ≤ (α + 2) * scale + 3 := by
    have ht := dist_triangle a q r
    rw [dist_comm r a]
    linarith only [ht, hq, hqr]
  have hper₁ : dist a b + dist b r + dist r a ≤ bound₁ := by
    have ht := dist_triangle b a r
    rw [dist_comm b a, dist_comm a r] at ht
    dsimp [bound₁]
    linarith only [ht, hab, har]
  obtain ⟨s, hs, hps⟩ := near_other_segments ab bToR rToA hp hper₁
  rcases hs with hs | hs
  · exact ⟨s, Or.inr (hbToR hs), hps.trans (le_add_of_nonneg_right hB₂)⟩
  · have hper₂ : dist r a + dist a q + dist q r ≤ bound₂ := by
      dsimp [bound₂]
      linarith only [har, hq, hqr]
    obtain ⟨w, hw, hsw⟩ := near_other_segments rToA aToQ qToR hs hper₂
    have hpw : dist p w ≤ B₁ + B₂ :=
      (dist_triangle p s w).trans (add_le_add hps hsw)
    rcases hw with hw | hw
    · exact ⟨w, Or.inl (haToQ hw), hpw⟩
    · refine ⟨b, Or.inr ⟨0, bc.val.source⟩, ?_⟩
      have hqw := dist_source_le qToR hw
      have hqwp := dist_triangle q w p
      rw [dist_comm w p] at hqwp
      have haq := dist_triangle a p q
      rw [dist_comm p q] at haq
      have hadd := dist_add_dist_eq_of_mem_segment ab hp
      linarith only [hqw, hqwp, haq, hadd, hq, hqr, hab, hpw]

private theorem perimeter_eq_cyclic (T : GeodesicTriangle X) (i : Fin 3) :
    T.perimeter = dist (T.v i) (T.v (i + 1)) +
      dist (T.v (i + 1)) (T.v (i + 2)) + dist (T.v (i + 2)) (T.v i) := by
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

/-- The distance from a point on a short side to the other two chosen sides
is bounded by the two indicated values of the perimeter slimness function. -/
theorem shortSide_infDist_le [Nonempty X] (hgeo : Geodesic X)
    (T : GeodesicTriangle X) (i : Fin 3) (α scale : ℝ)
    (hα : 0 < α) (hscale : 0 < scale) (hslim : triangleSlimness T ≤ scale + 1)
    (hshort : dist (T.v i) (T.v (i + 1)) ≤ α * scale) (p : X) (hp : p ∈ triangleSide T i) :
    Metric.infDist p (otherTriangleSides T i) ≤
      slimnessFunction X ((4 * α + 4) * scale + 6) +
        slimnessFunction X ((2 * α + 4) * scale + 6) := by
  have hT := (slimTriangle_iff_triangleSlimness_le T _).mpr hslim
  have h₁ : (i + 1) + 1 = i + 2 := by fin_cases i <;> decide
  have h₂ : (i + 1) + 2 = i := by fin_cases i <;> decide
  have h₃ : (i + 2) + 1 = i := by fin_cases i <;> decide
  have h₄ : (i + 2) + 2 = i + 1 := by fin_cases i <;> decide
  let ab := T.side i
  obtain ⟨bc, ca, hbc, hca⟩ :
      ∃ (bc : GeodesicSegment (T.v (i + 1)) (T.v (i + 2)))
        (ca : GeodesicSegment (T.v (i + 2)) (T.v i)),
        segmentImage bc = triangleSide T (i + 1) ∧ segmentImage ca = triangleSide T (i + 2) := by
    fin_cases i
    · exact ⟨T.side 1, T.side 2, rfl, rfl⟩
    · exact ⟨T.side 2, T.side 0, rfl, rfl⟩
    · exact ⟨T.side 0, T.side 1, rfl, rfl⟩
  by_cases hac : (α + 1) * scale + 2 ≤ dist (T.v i) (T.v (i + 2))
  · have hnear : ∀ q ∈ segmentImage (reverse ca),
        ∃ r ∈ segmentImage ab ∪ segmentImage bc, dist q r ≤ scale + 1 := by
      rw [segmentImage_reverse, hca, hbc]
      intro q hq
      obtain ⟨r, hr, hd⟩ := hT.2 (i + 2) q hq
      change r ∈ otherTriangleSides T (i + 2) at hr
      rw [otherSides_eq, h₃, h₄] at hr
      exact ⟨r, hr, hd⟩
    obtain ⟨w, hw, hd⟩ := shortSide_of_long_side hgeo ab (reverse ca) bc
      hα hscale hshort hac hnear hp
    rw [segmentImage_reverse, hca, hbc, union_comm, ← otherSides_eq] at hw
    exact (Metric.infDist_le_dist_of_mem hw).trans hd
  · by_cases hbcLong : (α + 1) * scale + 2 ≤ dist (T.v (i + 1)) (T.v (i + 2))
    · have hnear : ∀ q ∈ segmentImage bc,
          ∃ r ∈ segmentImage (reverse ab) ∪ segmentImage (reverse ca), dist q r ≤ scale + 1 := by
        rw [segmentImage_reverse ab, segmentImage_reverse ca, hbc, hca]
        intro q hq
        obtain ⟨r, hr, hd⟩ := hT.2 (i + 1) q hq
        change r ∈ otherTriangleSides T (i + 1) at hr
        rw [otherSides_eq, h₁, h₂, union_comm] at hr
        exact ⟨r, hr, hd⟩
      have hp' : p ∈ segmentImage (reverse ab) := by
        rw [segmentImage_reverse]
        exact hp
      obtain ⟨w, hw, hd⟩ := shortSide_of_long_side hgeo (reverse ab) bc (reverse ca)
        hα hscale ((dist_comm _ _).trans_le hshort) hbcLong hnear hp'
      rw [segmentImage_reverse, hbc, hca, ← otherSides_eq] at hw
      exact (Metric.infDist_le_dist_of_mem hw).trans hd
    · have hper : T.perimeter ≤ (4 * α + 4) * scale + 6 := by
        rw [perimeter_eq_cyclic T i, dist_comm (T.v (i + 2)) (T.v i)]
        have hmul := mul_nonneg hα.le hscale.le
        linarith only [hshort, lt_of_not_ge hac, lt_of_not_ge hbcLong, hmul, hscale]
      have hT' := (slimTriangle_iff_triangleSlimness_le T _).mpr
        (triangleSlimness_le_slimnessFunction T _ hper)
      obtain ⟨w, hw, hd⟩ := hT'.2 i p hp
      have hB₂ : 0 ≤ slimnessFunction X ((2 * α + 4) * scale + 6) :=
        (slimnessFunction_bounds _ (by positivity)).1
      exact (Metric.infDist_le_dist_of_mem hw).trans (hd.trans (le_add_of_nonneg_right hB₂))

end Geo05
