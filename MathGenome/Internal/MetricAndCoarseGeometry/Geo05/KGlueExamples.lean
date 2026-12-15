import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.KGlueExamples
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.KSeam
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.SegmentLaws
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.Trees
import Mathlib.Tactic.FinCases

open Metric Set unitInterval

namespace Geo05.GlueExample

open GlueExampleSpec (pointEmbedding Cross left right)

noncomputable section

abbrev GluedLines : GlueExampleSpec.CrossType := Cross

abbrev arms : GlueExampleSpec.ArmsType := GlueExampleSpec.arms

variable {p q : ℝ}

private theorem dist_left (x y : ℝ) : dist (left (p := p) (q := q) x) (left y) = dist x y := by
  rw [(Geo05.toGlueL_isometry (pointEmbedding p) (pointEmbedding q)).dist_eq]
  simp [Real.dist_eq]

private theorem dist_right (x y : ℝ) :
    dist (right (p := p) (q := q) x) (right y) = dist x y := by
  rw [(Geo05.toGlueR_isometry (pointEmbedding p) (pointEmbedding q)).dist_eq]
  simp [Real.dist_eq]

private theorem dist_cross (x y : ℝ) :
    dist (left (p := p) (q := q) x) (right y) = dist x 0 + dist y 0 := by
  rw [Geo05.dist_toGlueL_toGlueR]
  change (⨅ _ : PUnit.{1}, dist (x + p) p + dist (y + q) q) = _
  simp

private theorem dist_cross' (x y : ℝ) :
    dist (right (p := p) (q := q) x) (left y) = dist y 0 + dist x 0 := by
  rw [dist_comm, dist_cross]

private theorem origins : left (p := p) (q := q) 0 = right 0 := by
  simpa only [left, right, zero_add, Function.comp_apply] using
    congrFun (toGlue_commute (pointEmbedding p) (pointEmbedding q)) PUnit.unit

private theorem pieces (x : Cross p q) : (∃ t, left t = x) ∨ (∃ t, right t = x) := by
  have hx : x ∈ range (toGlueL (pointEmbedding p) (pointEmbedding q)) ∪
      range (toGlueR (pointEmbedding p) (pointEmbedding q)) := by
    rw [Geo05.range_toGlueL_union_toGlueR]
    exact mem_univ x
  rcases hx with ⟨t, rfl⟩ | ⟨t, rfl⟩
  · exact Or.inl ⟨t - p, by simp [left]⟩
  · exact Or.inr ⟨t - q, by simp [right]⟩

theorem fourArms : GlueExampleSpec.fourArms := by
  intro p q
  change (∀ i, GlueExampleSpec.arms p q i ⟨0, by simp⟩ = left 0) ∧ _ ∧ _
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨(_ | _), (_ | _)⟩ <;> simp [GlueExampleSpec.arms, ← origins]
  · intro x
    rcases pieces x with ⟨t, rfl⟩ | ⟨t, rfl⟩
    · by_cases h : 0 ≤ t
      · exact ⟨(false, false), ⟨t, h⟩, rfl⟩
      · exact ⟨(false, true), ⟨-t, neg_nonneg.mpr (le_of_not_ge h)⟩, by simp [GlueExampleSpec.arms]⟩
    · by_cases h : 0 ≤ t
      · exact ⟨(true, false), ⟨t, h⟩, rfl⟩
      · exact ⟨(true, true), ⟨-t, neg_nonneg.mpr (le_of_not_ge h)⟩, by simp [GlueExampleSpec.arms]⟩
  · rintro ⟨(_ | _), (_ | _)⟩ ⟨(_ | _), (_ | _)⟩ r s
    all_goals
      have hr : 0 ≤ (r : ℝ) := r.property
      have hs : 0 ≤ (s : ℝ) := s.property
      change _ = if _ then dist (r : ℝ) (s : ℝ) else _
      simp [GlueExampleSpec.arms, dist_left, dist_right, dist_cross, dist_cross',
        Real.dist_eq, abs_of_nonneg, hr, hs, abs_sub_comm,
        abs_of_nonneg (add_nonneg hr hs), abs_of_nonneg (add_nonneg hs hr)]
    all_goals exact add_comm _ _

private def FourPoint {X : Type*} [MetricSpace X] : Prop :=
  ∀ a b c d : X, dist a b + dist c d ≤
    max (dist a c + dist b d) (dist a d + dist b c)

private theorem fourPoint_real : FourPoint (X := ℝ) := by
  intro a b c d
  rw [le_max_iff]
  simp only [Real.dist_eq]
  rcases le_total a b with h | h <;> rcases le_total c d with h' | h'
  · right
    rw [abs_of_nonpos (sub_nonpos.mpr h), abs_of_nonpos (sub_nonpos.mpr h')]
    linarith only [neg_abs_le (a - d), le_abs_self (b - c)]
  · left
    rw [abs_of_nonpos (sub_nonpos.mpr h), abs_of_nonneg (sub_nonneg.mpr h')]
    linarith only [neg_abs_le (a - c), le_abs_self (b - d)]
  · left
    rw [abs_of_nonneg (sub_nonneg.mpr h), abs_of_nonpos (sub_nonpos.mpr h')]
    linarith only [le_abs_self (a - c), neg_abs_le (b - d)]
  · right
    rw [abs_of_nonneg (sub_nonneg.mpr h), abs_of_nonneg (sub_nonneg.mpr h')]
    linarith only [le_abs_self (a - d), neg_abs_le (b - c)]

-- With three points in one line, replace the fourth by the seam on that line.
-- Its distance to the seam contributes equally to all three opposite sums.
-- With two points in each line, the two fully crossing sums agree and the
-- within-line sum is bounded by them by the triangle inequality.
private theorem fourPoint_cross : FourPoint (X := Cross p q) := by
  intro a b c d
  rcases pieces a with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;>
    rcases pieces b with ⟨b, rfl⟩ | ⟨b, rfl⟩ <;>
    rcases pieces c with ⟨c, rfl⟩ | ⟨c, rfl⟩ <;>
    rcases pieces d with ⟨d, rfl⟩ | ⟨d, rfl⟩
  all_goals simp only [dist_left, dist_right, dist_cross, dist_cross']
  · exact fourPoint_real a b c d
  · have hh := fourPoint_real a b c 0
    rw [le_max_iff] at hh ⊢
    rcases hh with hh | hh
    · left; linarith only [hh]
    · right; linarith only [hh]
  · have hh := fourPoint_real a b 0 d
    rw [le_max_iff] at hh ⊢
    simp only [dist_comm (0 : ℝ)] at hh
    rcases hh with hh | hh
    · left; linarith only [hh]
    · right; linarith only [hh]
  · rw [le_max_iff]
    left
    have hab := dist_triangle a 0 b
    have hcd := dist_triangle c 0 d
    rw [dist_comm 0 b] at hab
    rw [dist_comm 0 d] at hcd
    linarith only [hab, hcd]
  · have hh := fourPoint_real a 0 c d
    rw [le_max_iff] at hh ⊢
    simp only [dist_comm (0 : ℝ)] at hh
    rcases hh with hh | hh
    · left; linarith only [hh]
    · right; linarith only [hh]
  · rw [le_max_iff]
    right
    linarith only
  · rw [le_max_iff]
    left
    linarith only
  · have hh := fourPoint_real 0 b c d
    rw [le_max_iff] at hh ⊢
    simp only [dist_comm (0 : ℝ)] at hh
    rcases hh with hh | hh
    · left; linarith only [hh]
    · right; linarith only [hh]
  · have hh := fourPoint_real 0 b c d
    rw [le_max_iff] at hh ⊢
    simp only [dist_comm (0 : ℝ)] at hh
    rcases hh with hh | hh
    · left; linarith only [hh]
    · right; linarith only [hh]
  · rw [le_max_iff]
    left
    linarith only
  · rw [le_max_iff]
    right
    linarith only
  · have hh := fourPoint_real a 0 c d
    rw [le_max_iff] at hh ⊢
    simp only [dist_comm (0 : ℝ)] at hh
    rcases hh with hh | hh
    · left; linarith only [hh]
    · right; linarith only [hh]
  · rw [le_max_iff]
    left
    have hab := dist_triangle a 0 b
    have hcd := dist_triangle c 0 d
    rw [dist_comm 0 b] at hab
    rw [dist_comm 0 d] at hcd
    linarith only [hab, hcd]
  · have hh := fourPoint_real a b 0 d
    rw [le_max_iff] at hh ⊢
    simp only [dist_comm (0 : ℝ)] at hh
    rcases hh with hh | hh
    · left; linarith only [hh]
    · right; linarith only [hh]
  · have hh := fourPoint_real a b c 0
    rw [le_max_iff] at hh ⊢
    rcases hh with hh | hh
    · left; linarith only [hh]
    · right; linarith only [hh]
  · exact fourPoint_real a b c d

private theorem real_between (x y r : ℝ) (hr : 0 ≤ r) (hr' : r ≤ dist x y) :
    ∃ z : ℝ, dist x z = r ∧ dist z y = dist x y - r := by
  rcases le_total x y with h | h
  · have d : dist x y = y - x := by rw [Real.dist_eq, abs_of_nonpos (by linarith)]; ring
    rw [d] at hr' ⊢
    refine ⟨x + r, ?_, ?_⟩ <;>
      rw [Real.dist_eq, abs_of_nonpos (by linarith)] <;> ring
  · have d : dist x y = x - y := by rw [Real.dist_eq, abs_of_nonneg (by linarith)]
    rw [d] at hr' ⊢
    refine ⟨x - r, ?_, ?_⟩ <;>
      rw [Real.dist_eq, abs_of_nonneg (by linarith)] <;> ring

/-- Travel towards the origin on the first line and then away from it on the second. -/
private theorem between_crossPieces {f g : ℝ → Cross p q} (hf : Isometry f) (hg : Isometry g)
    (hfg : ∀ x y, dist (f x) (g y) = dist x 0 + dist y 0)
    (x y r : ℝ) (hr : 0 ≤ r) (hr' : r ≤ dist (f x) (g y)) :
    ∃ z, dist (f x) z = r ∧ dist z (g y) = dist (f x) (g y) - r := by
  rw [hfg] at hr' ⊢
  by_cases h : r ≤ dist x 0
  · obtain ⟨z, hz, hz'⟩ := real_between x 0 r hr h
    exact ⟨f z, by rw [hf.dist_eq, hz], by rw [hfg, hz']; ring⟩
  · obtain ⟨z, hz, hz'⟩ := real_between 0 y (r - dist x 0) (by linarith)
      (by rw [dist_comm 0 y]; linarith)
    refine ⟨g z, ?_, ?_⟩
    · rw [hfg, dist_comm z 0, hz]; ring
    · rw [hg.dist_eq, hz', dist_comm 0 y]; ring

private theorem cross_between (x y : Cross p q) (r : ℝ) (hr : 0 ≤ r) (hr' : r ≤ dist x y) :
    ∃ z, dist x z = r ∧ dist z y = dist x y - r := by
  rcases pieces x with ⟨x, rfl⟩ | ⟨x, rfl⟩ <;> rcases pieces y with ⟨y, rfl⟩ | ⟨y, rfl⟩
  · rw [dist_left] at hr' ⊢
    obtain ⟨z, hz, hz'⟩ := real_between x y r hr hr'
    exact ⟨left z, (dist_left ..).trans hz, (dist_left ..).trans hz'⟩
  · exact between_crossPieces (Isometry.of_dist_eq dist_left) (Isometry.of_dist_eq dist_right)
      dist_cross x y r hr hr'
  · exact between_crossPieces (Isometry.of_dist_eq dist_right) (Isometry.of_dist_eq dist_left)
      (fun x y => (dist_cross' x y).trans (add_comm ..)) x y r hr hr'
  · rw [dist_right] at hr' ⊢
    obtain ⟨z, hz, hz'⟩ := real_between x y r hr hr'
    exact ⟨right z, (dist_right ..).trans hz, (dist_right ..).trans hz'⟩

section TreeGeometry

variable {X : Type*} [MetricSpace X]

private theorem eq_of_between (h : FourPoint (X := X)) {x y p q : X}
    (hp : dist x p + dist p y = dist x y)
    (hq : dist x q + dist q y = dist x y) (hr : dist x p = dist x q) : p = q := by
  have hb := h p q x y
  rw [le_max_iff, dist_comm p x, dist_comm q x] at hb
  apply dist_le_zero.mp
  rcases hb with hb | hb <;> linarith only [hp, hq, hr, hb]

-- The chosen points follow the explicit interpolation witnesses. The four-point
-- inequality gives the upper distance bound and the triangle inequality gives
-- the lower bound, so the parametrization is by arclength.
private theorem geodesic_of_between (h : FourPoint (X := X))
    (between : ∀ x y : X, ∀ r, 0 ≤ r → r ≤ dist x y →
      ∃ z, dist x z = r ∧ dist z y = dist x y - r) : Geodesic X := by
  intro x y
  let f (r : SegmentSpec.ArcInterval x y) := (between x y r r.property.1 r.property.2).choose
  have hf (r : SegmentSpec.ArcInterval x y) :
      dist x (f r) = (r : ℝ) ∧ dist (f r) y = dist x y - (r : ℝ) :=
    (between x y r r.property.1 r.property.2).choose_spec
  refine ⟨⟨f, Isometry.of_dist_eq ?_, ?_, ?_⟩⟩
  · intro r s
    have hp := h (f r) (f s) x y
    rw [le_max_iff, dist_comm (f r) x, dist_comm (f s) x,
      (hf r).1, (hf r).2, (hf s).1, (hf s).2] at hp
    have h₁ := dist_triangle x (f r) (f s)
    have h₂ := dist_triangle x (f s) (f r)
    rw [(hf s).1, (hf r).1] at h₁
    rw [(hf r).1, (hf s).1, dist_comm (f s) (f r)] at h₂
    change dist (f r) (f s) = |(r : ℝ) - (s : ℝ)|
    rcases hp with hp | hp
    all_goals
      rcases le_total (r : ℝ) (s : ℝ) with hrs | hsr
      · rw [abs_of_nonpos (sub_nonpos.mpr hrs)]
        linarith only [hp, h₁, hrs]
      · rw [abs_of_nonneg (sub_nonneg.mpr hsr)]
        linarith only [hp, h₂, hsr]
  · exact (dist_eq_zero.mp (hf (SegmentSpec.arcStart x y)).1).symm
  · apply dist_eq_zero.mp
    exact (hf (SegmentSpec.arcEnd x y)).2.trans (sub_self _)

private theorem unique_segments (h : FourPoint (X := X)) (x y : X) :
    Subsingleton (GeodesicSegment x y) := by
  refine ⟨fun p q => Subtype.ext (Path.ext (funext fun t => ?_))⟩
  change p.val t = q.val t
  apply eq_of_between h (x := x) (y := y)
  · rw [SegmentLaws.dist_source, SegmentLaws.dist_target]; ring
  · rw [SegmentLaws.dist_source, SegmentLaws.dist_target]; ring
  · rw [SegmentLaws.dist_source, SegmentLaws.dist_source]

private theorem exists_arc_fraction {r L : ℝ} (hr : 0 ≤ r) (hL : r ≤ L) :
    ∃ t : I, (t : ℝ) * L = r := by
  by_cases hz : L = 0
  · exact ⟨0, by simp [hz]; linarith⟩
  · have hp : 0 < L := lt_of_le_of_ne (hr.trans hL) (Ne.symm hz)
    exact ⟨⟨r / L, div_nonneg hr hp.le, (div_le_one hp).mpr hL⟩, div_mul_cancel₀ r hz⟩

-- The distances prescribe where the branchpoint lies on the side from x to y.
-- At that parameter the two terms of the four-point maximum agree.
private theorem branchpoint (h : FourPoint (X := X)) (hg : Geodesic X) (x y z : X) :
    ∃ b, dist x y = dist x b + dist y b ∧
      dist x z = dist x b + dist z b ∧ dist y z = dist y b + dist z b := by
  let a := (dist x y + dist x z - dist y z) / 2
  have h₁ := dist_triangle y x z
  rw [dist_comm y x] at h₁
  have h₂ := dist_triangle x y z
  obtain ⟨t, ht⟩ := exists_arc_fraction (L := dist x y) (r := a)
    (by dsimp [a]; linarith only [h₁]) (by dsimp [a]; linarith only [h₂])
  obtain ⟨p⟩ := geodesic_iff_normalized.mp hg x y
  let b := p.val t
  have hx : dist x b = a := (SegmentLaws.dist_source p t).trans ht
  have hy : dist y b = dist x y - a := by
    rw [dist_comm y b]
    change dist (p.val t) y = _
    rw [SegmentLaws.dist_target, sub_mul, one_mul, ht]
  have hb := h z b x y
  rw [le_max_iff, dist_comm z x, dist_comm z y, dist_comm b x, dist_comm b y, hx, hy] at hb
  have hl := dist_triangle x b z
  rw [hx, dist_comm b z] at hl
  refine ⟨b, ?_, ?_, ?_⟩
  · rw [hx, hy]; ring
  · rw [hx]
    dsimp [a] at *
    rcases hb with hb | hb <;> linarith only [hb, hl]
  · rw [hy]
    dsimp [a] at *
    rcases hb with hb | hb <;> linarith only [hb, hl]

private theorem dist_leg_extend {x y b : X} (hlab : dist x y = dist x b + dist y b)
    (leg : GeodesicSegment x b) (t : I) :
    dist (leg.val t) y = dist x y - (t : ℝ) * dist x b := by
  have h₁ := dist_triangle x (leg.val t) y
  have h₂ := dist_triangle (leg.val t) b y
  rw [SegmentLaws.dist_source] at h₁
  rw [SegmentLaws.dist_target, dist_comm b y, sub_mul, one_mul] at h₂
  linarith only [h₁, h₂, hlab]

-- The two endpoint distances determine a point of a side, including for a
-- constant side. This gives a common test for its arclength graph and the legs.
private theorem mem_side_graph (h : FourPoint (X := X)) {x y : X}
    (side : GeodesicSegment x y) (r : ℝ) (p : X) :
    (r, p) ∈ range (fun t : I => ((t : ℝ) * dist x y, side.val t)) ↔
      dist x p = r ∧ dist p y = dist x y - r := by
  constructor
  · rintro ⟨t, ht⟩
    have hr := congrArg Prod.fst ht
    have hp := congrArg Prod.snd ht
    change (t : ℝ) * dist x y = r at hr
    change side.val t = p at hp
    rw [← hp, ← hr, SegmentLaws.dist_source, SegmentLaws.dist_target, sub_mul, one_mul]
    exact ⟨rfl, rfl⟩
  · rintro ⟨hx, hy⟩
    obtain ⟨t, ht⟩ := exists_arc_fraction (L := dist x y) (r := r)
      (by rw [← hx]; exact dist_nonneg)
      (by linarith only [hy, dist_nonneg (x := p) (y := y)])
    refine ⟨t, Prod.ext ht ?_⟩
    have hs := SegmentLaws.dist_source side t
    rw [ht] at hs
    apply eq_of_between h (x := x) (y := y)
    · rw [SegmentLaws.dist_source, SegmentLaws.dist_target]; ring
    · linarith only [hx, hy]
    · exact hs.trans hx.symm

private theorem side_graph_union (h : FourPoint (X := X)) {x y b : X}
    (hsum : dist x y = dist x b + dist y b) (side : GeodesicSegment x y)
    (lx : GeodesicSegment x b) (ly : GeodesicSegment y b) :
    range (fun t : I => ((t : ℝ) * dist x y, side.val t)) =
      range (fun t : I => ((t : ℝ) * dist x b, lx.val t)) ∪
      range (fun t : I => (dist x y - (t : ℝ) * dist y b, ly.val t)) := by
  ext ⟨r, p⟩
  rw [mem_side_graph h]
  have hsum' : dist y x = dist y b + dist x b := by rw [dist_comm y x, hsum, add_comm]
  constructor
  · rintro ⟨hx, hy⟩
    by_cases hr : r ≤ dist x b
    · left
      apply (mem_side_graph h lx r p).mpr
      obtain ⟨t, ht⟩ := exists_arc_fraction (by rw [← hx]; exact dist_nonneg) hr
      have h₁ : dist x (lx.val t) = r := (SegmentLaws.dist_source lx t).trans ht
      have h₂ := dist_leg_extend hsum lx t
      rw [ht] at h₂
      have he : lx.val t = p :=
        eq_of_between h (x := x) (y := y) (by linarith only [h₁, h₂])
          (by linarith only [hx, hy]) (h₁.trans hx.symm)
      refine ⟨hx, ?_⟩
      rw [← he, SegmentLaws.dist_target, sub_mul, one_mul, ht]
    · right
      obtain ⟨t, ht⟩ := exists_arc_fraction (L := dist y b) (r := dist x y - r)
        (by rw [← hy]; exact dist_nonneg) (by linarith only [hsum, hr])
      refine ⟨t, Prod.ext (by change dist x y - (t : ℝ) * dist y b = r; rw [ht]; ring) ?_⟩
      change ly.val t = p
      have h₁ := SegmentLaws.dist_source ly t
      have h₂ := dist_leg_extend hsum' ly t
      rw [ht] at h₁ h₂
      rw [dist_comm y x] at h₂
      apply eq_of_between h (x := y) (y := x)
      · rw [dist_comm y x]
        linarith only [h₁, h₂]
      · rw [dist_comm y p, dist_comm p x, dist_comm y x]
        linarith only [hx, hy]
      · exact h₁.trans (by rw [dist_comm y p, hy])
  · rintro (⟨t, ht⟩ | ⟨t, ht⟩)
    · cases ht
      exact ⟨SegmentLaws.dist_source lx t, dist_leg_extend hsum lx t⟩
    · cases ht
      exact ⟨(dist_comm ..).trans ((dist_leg_extend hsum' ly t).trans
        (by rw [dist_comm y x])), by rw [dist_comm, SegmentLaws.dist_source]; ring⟩

private theorem leg_intersection {x y b : X} (hsum : dist x y = dist x b + dist y b)
    (lx : GeodesicSegment x b) (ly : GeodesicSegment y b) :
    range lx.val ∩ range ly.val = {b} := by
  ext p
  constructor
  · rintro ⟨⟨s, hs⟩, ⟨t, ht⟩⟩
    have h₁ := SegmentLaws.dist_source lx s
    have h₂ := SegmentLaws.dist_target lx s
    have h₃ := SegmentLaws.dist_source ly t
    have h₄ := SegmentLaws.dist_target ly t
    rw [hs] at h₁ h₂
    rw [ht] at h₃ h₄
    rw [sub_mul, one_mul] at h₂ h₄
    have hxy := dist_triangle x p y
    rw [dist_comm p y] at hxy
    exact mem_singleton_iff.mpr <| dist_le_zero.mp <| by
      linarith only [h₁, h₂, h₃, h₄, hxy, hsum]
  · rintro rfl
    exact ⟨⟨1, lx.val.target⟩, ⟨1, ly.val.target⟩⟩

end TreeGeometry

theorem realTree : GlueExampleSpec.realTree := by
  intro p q
  have hg := geodesic_of_between (fourPoint_cross (p := p) (q := q)) cross_between
  refine ⟨hg, unique_segments fourPoint_cross, fun T => ?_⟩
  obtain ⟨b, h01, h02, h12⟩ := branchpoint fourPoint_cross hg (T.v 0) (T.v 1) (T.v 2)
  let leg (i : Fin 3) := (geodesic_iff_normalized.mp hg (T.v i) b).some
  have hadd (i j : Fin 3) (hij : i ≠ j) :
      dist (T.v i) (T.v j) = dist (T.v i) b + dist (T.v j) b := by
    fin_cases i <;> fin_cases j <;> (first | contradiction | assumption |
      rwa [dist_comm, add_comm])
  exact ⟨b, leg, fun i j hij => leg_intersection (hadd i j hij) (leg i) (leg j), fun i => by
    have hn : i ≠ i + 1 := by fin_cases i <;> decide
    exact ⟨hadd i (i + 1) hn, side_graph_union fourPoint_cross (hadd i (i + 1) hn)
      (T.side i) (leg i) (leg (i + 1))⟩⟩

end

end Geo05.GlueExample
