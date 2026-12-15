import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.Trees
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.Asdim
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.SegmentLaws
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Linarith

/-! The upper bound on the asymptotic dimension of real trees. -/

open Set unitInterval

namespace Geo05

universe u

variable {X : Type u} [MetricSpace X]

open LinearAlgebraicGroups.Geometry.GeodesicSegment (reverse)

private theorem exists_point_at_depth {o x : X} (p : GeodesicSegment o x) {r : ℝ}
    (hr : 0 ≤ r) (hle : r ≤ dist o x) :
    ∃ a ∈ range p.val, dist o a = r := by
  by_cases hd : dist o x = 0
  · have hr0 : r = 0 := le_antisymm (hle.trans_eq hd) hr
    exact ⟨p.val 0, ⟨0, rfl⟩, by rw [p.val.source, dist_self, hr0]⟩
  · have hdpos : 0 < dist o x := lt_of_le_of_ne dist_nonneg (Ne.symm hd)
    let t : I := ⟨r / dist o x, div_nonneg hr dist_nonneg, (div_le_one hdpos).2 hle⟩
    exact ⟨p.val t, ⟨t, rfl⟩,
      (SegmentLaws.dist_source p t).trans (div_mul_cancel₀ r hd)⟩

private theorem point_at_depth_unique {o x a b : X} (p : GeodesicSegment o x)
    (ha : a ∈ range p.val) (hb : b ∈ range p.val) (h : dist o a = dist o b) : a = b := by
  obtain ⟨s, rfl⟩ := ha
  obtain ⟨t, rfl⟩ := hb
  by_cases hd : dist o x = 0
  · exact dist_eq_zero.mp ((p.property s t).trans (by rw [hd, mul_zero]))
  · rw [SegmentLaws.dist_source, SegmentLaws.dist_source] at h
    have hst : s = t := Subtype.ext (mul_right_cancel₀ hd h)
    rw [hst]

private theorem dist_from_ancestor {o x a : X} (p : GeodesicSegment o x)
    (ha : a ∈ range p.val) : dist a x = dist o x - dist o a := by
  obtain ⟨s, rfl⟩ := ha
  rw [SegmentLaws.dist_source, SegmentLaws.dist_target, sub_mul, one_mul]

/-- Both rooted sides contain the root leg, so they share a point at every depth
up to the branchpoint. The side lengths give the distance beyond that point. -/
private theorem tripod_branches (hTree : IsRealTree X) {o x y : X}
    (p : GeodesicSegment o x) (q : GeodesicSegment o y) :
    ∃ b : X, dist x y = dist o x + dist o y - 2 * dist o b ∧
      ∀ r, 0 ≤ r → r ≤ dist o b →
        ∃ a, a ∈ range p.val ∧ a ∈ range q.val ∧ dist o a = r := by
  let v : Fin 3 → X := ![o, x, y]
  let T : GeodesicTriangle X :=
    ⟨v, fun i => Classical.choice ((geodesic_iff_normalized.mp hTree.1) (v i) (v (i + 1)))⟩
  obtain ⟨b, leg, _, hSides⟩ := hTree.2.2 T
  have h₀ : dist o x = dist o b + dist x b := (hSides 0).1
  have h₁ : dist x y = dist x b + dist y b := (hSides 1).1
  have h₂ : dist y o = dist y b + dist o b := (hSides 2).1
  have hp : T.side 0 = p := (hTree.2.1 o x).elim _ _
  have hq : T.side 2 = reverse q := (hTree.2.1 y o).elim _ _
  refine ⟨b, ?_, ?_⟩
  · rw [dist_comm y o] at h₂
    linarith
  · intro r hr hle
    obtain ⟨a, ⟨t, ht⟩, ha⟩ := exists_point_at_depth (leg 0) hr hle
    refine ⟨a, ?_, ?_, ha⟩
    · have hm : ((t : ℝ) * dist o b, a) ∈
          range (fun s : I => ((s : ℝ) * dist o x, (T.side 0).val s)) := by
        exact (hSides 0).2.symm ▸ (Or.inl ⟨t, Prod.ext rfl ht⟩)
      obtain ⟨s, hs⟩ := hm
      exact ⟨s, (congrArg (fun g : GeodesicSegment o x => g.val s) hp).symm.trans
        (congrArg Prod.snd hs)⟩
    · have hm : (dist y o - (t : ℝ) * dist o b, a) ∈
          range (fun s : I => ((s : ℝ) * dist y o, (T.side 2).val s)) := by
        exact (hSides 2).2.symm ▸ (Or.inr ⟨t, Prod.ext rfl ht⟩)
      obtain ⟨s, hs⟩ := hm
      refine ⟨σ s, ?_⟩
      rw [← SegmentLaws.reverse_apply, ← hq]
      exact congrArg Prod.snd hs

/-- In the bottom band the cutoff is zero, so the only possible ancestor is the root. -/
private def bandPiece {o : X} (p : ∀ x : X, GeodesicSegment o x) (L R : ℝ)
    (n : ℕ) (a : X) : Set X :=
  {x | (n : ℝ) * L ≤ dist o x ∧ dist o x < ((n : ℝ) + 1) * L ∧
    a ∈ range (p x).val ∧ dist o a = max 0 ((n : ℝ) * L - R)}

private theorem bandPiece_diam {o : X} (p : ∀ x : X, GeodesicSegment o x)
    {L R : ℝ} {n : ℕ} {a x y : X} (hx : x ∈ bandPiece p L R n a)
    (hy : y ∈ bandPiece p L R n a) : dist x y ≤ 2 * (L + R) := by
  obtain ⟨_, hxUpper, hxPath, ha⟩ := hx
  obtain ⟨_, hyUpper, hyPath, _⟩ := hy
  have hax := dist_from_ancestor (p x) hxPath
  have hay := dist_from_ancestor (p y) hyPath
  have hdepth : (n : ℝ) * L - R ≤ dist o a := ha ▸ le_max_right _ _
  have hxy := dist_triangle_left x y a
  linarith

private theorem bandPiece_same_level_sep (hTree : IsRealTree X) {o : X}
    (p : ∀ x : X, GeodesicSegment o x) {L R : ℝ} {n : ℕ} {a b x y : X}
    (hab : a ≠ b) (hx : x ∈ bandPiece p L R n a) (hy : y ∈ bandPiece p L R n b) :
    2 * R ≤ dist x y := by
  obtain ⟨hxLower, _, hxPath, ha⟩ := hx
  obtain ⟨hyLower, _, hyPath, hb⟩ := hy
  obtain ⟨c, hdist, hCommon⟩ := tripod_branches hTree (p x) (p y)
  have hbranch : dist o c < max 0 ((n : ℝ) * L - R) := by
    by_contra! hle
    obtain ⟨z, hzX, hzY, hz⟩ := hCommon _ (le_max_left _ _) hle
    exact hab ((point_at_depth_unique (p x) hxPath hzX (ha.trans hz.symm)).trans
      (point_at_depth_unique (p y) hzY hyPath (hz.trans hb.symm)))
  have hc : dist o c < (n : ℝ) * L - R := by
    rcases max_choice (0 : ℝ) ((n : ℝ) * L - R) with h | h
    · exact (not_lt_of_ge dist_nonneg (h ▸ hbranch)).elim
    · exact h ▸ hbranch
  linarith

private theorem bandPiece_level_gap {o : X} (p : ∀ x : X, GeodesicSegment o x)
    {L R : ℝ} (hL : 0 ≤ L) {n m : ℕ} (hnm : n + 2 ≤ m) {a b x y : X}
    (hx : x ∈ bandPiece p L R n a) (hy : y ∈ bandPiece p L R m b) :
    L ≤ dist x y := by
  have hcast : (n : ℝ) + 2 ≤ (m : ℝ) := by exact_mod_cast hnm
  have hgap := mul_le_mul_of_nonneg_right hcast hL
  have hxy := dist_triangle o x y
  linarith only [hgap, hxy, hx.2.1, hy.1]

private theorem realTree_band_cover (hTree : IsRealTree X) (o : X) {R L : ℝ}
    (hR : 0 < R) (hRL : R < L) :
    ∃ (families : Fin 2 → Set (Set X)),
      (∀ x : X, ∃ i, ∃ s ∈ families i, x ∈ s) ∧
      (∀ i, ∀ s ∈ families i, ∀ x ∈ s, ∀ y ∈ s, dist x y ≤ 2 * (L + R)) ∧
      ∀ i, ∀ s ∈ families i, ∀ t ∈ families i, s ≠ t →
        ENNReal.ofReal R < setEDist X s t := by
  classical
  have hL := hR.trans hRL
  let p (x : X) : GeodesicSegment o x :=
    Classical.choice (geodesic_iff_normalized.mp hTree.1 o x)
  let families (i : Fin 2) : Set (Set X) :=
    {s | ∃ (n : ℕ) (a : X), n % 2 = i.val ∧ s = bandPiece p L R n a ∧ s.Nonempty}
  refine ⟨families, ?_, ?_, ?_⟩
  · intro x
    let n := ⌊dist o x / L⌋₊
    have hlo : (n : ℝ) * L ≤ dist o x :=
      (le_div_iff₀ hL).mp (Nat.floor_le (div_nonneg dist_nonneg hL.le))
    have hhi : dist o x < ((n : ℝ) + 1) * L :=
      (div_lt_iff₀ hL).mp (Nat.lt_floor_add_one _)
    have hr : max 0 ((n : ℝ) * L - R) ≤ dist o x :=
      max_le dist_nonneg ((sub_le_self _ hR.le).trans hlo)
    obtain ⟨a, ha, had⟩ := exists_point_at_depth (p x) (le_max_left _ _) hr
    have hmem : x ∈ bandPiece p L R n a := ⟨hlo, hhi, ha, had⟩
    exact ⟨⟨n % 2, Nat.mod_lt _ (by decide)⟩, bandPiece p L R n a,
      ⟨n, a, rfl, rfl, ⟨x, hmem⟩⟩, hmem⟩
  · rintro i s ⟨n, a, _, rfl, _⟩ x hx y hy
    exact bandPiece_diam p hx hy
  · rintro i s ⟨n, a, hn, rfl, _⟩ t ⟨m, b, hm, rfl, _⟩ hst
    apply (setEDist_gt_iff hR.le).mpr
    refine ⟨min (2 * R) L, lt_min (by linarith) hRL, ?_⟩
    intro x hx y hy
    rcases lt_trichotomy n m with hnm | rfl | hmn
    · have hgap : n + 2 ≤ m := by omega
      exact (min_le_right _ _).trans (bandPiece_level_gap p hL.le hgap hx hy)
    · have hab : a ≠ b := fun h => hst (by rw [h])
      exact (min_le_left _ _).trans (bandPiece_same_level_sep hTree p hab hx hy)
    · have hgap : m + 2 ≤ n := by omega
      rw [dist_comm x y]
      exact (min_le_right _ _).trans (bandPiece_level_gap p hL.le hgap hy hx)

/-- Every real tree has asymptotic dimension at most one. -/
theorem realTree_asdimLE_one (hTree : IsRealTree X) : AsdimLE X 1 := by
  intro R hR
  rcases isEmpty_or_nonempty X with hEmpty | ⟨⟨o⟩⟩
  · exact ⟨fun _ => ∅, 0, hEmpty.elim, by simp, by simp⟩
  · obtain ⟨families, hc, hd, hs⟩ :=
      realTree_band_cover hTree o hR (lt_add_of_pos_right R zero_lt_one)
    exact ⟨families, 2 * (R + 1 + R), hc, hd, hs⟩

end Geo05
