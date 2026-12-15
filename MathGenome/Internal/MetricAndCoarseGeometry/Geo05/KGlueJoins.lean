import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.KSeam
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.KSeamMinimum
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.GeodesicLength
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.KGlueJoins

/-! Geodesic joins and the intrinsic metric of the glued space. -/

set_option autoImplicit false

open Metric Set
open Geo05.SegmentSpec (ArcInterval arcStart arcEnd)
open LinearAlgebraicGroups.Geometry.GeodesicSegment (mapIsometry reverse)

namespace Geo05.KGlueJoins

universe u v w

private theorem normalizedSegmentOfCAT {X : Type v} [MetricSpace X]
    (hX : CAT 0 X) (x y : X) : Nonempty (GeodesicSegment x y) :=
  hX.1 x y (by simp [Specs.Geo05.KModels.DValue])

variable {A : Type u} {X : Type v} {Y : Type w}
  [MetricSpace A] [MetricSpace X] [MetricSpace Y] [Nonempty A] [CompleteSpace A]
  (hX : CAT 0 X) (hY : CAT 0 Y)
  {i : A → X} {j : A → Y} (hi : Isometry i) (hj : Isometry j)
  (hci : GeodesicConvex (range i)) (hcj : GeodesicConvex (range j))

include hX hY hci hcj

/-- A shortest route through the seam gives a unit segment between the two pieces. -/
theorem exists_cross_segment (x : X) (y : Y) :
    ∃ (a : A) (p : UnitSegment x (i a)) (q : UnitSegment (j a) y)
      (r : UnitSegment (toGlueL hi hj x) (toGlueR hi hj y)),
      dist (toGlueL hi hj x) (toGlueR hi hj y) = dist x (i a) + dist (j a) y ∧
      (∀ (t : ArcInterval (toGlueL hi hj x) (toGlueR hi hj y)) (s : ArcInterval x (i a)),
        (t : ℝ) = (s : ℝ) → r.val t = toGlueL hi hj (p.val s)) ∧
      (∀ (t : ArcInterval (toGlueL hi hj x) (toGlueR hi hj y)) (s : ArcInterval (j a) y),
        (t : ℝ) = dist x (i a) + (s : ℝ) → r.val t = toGlueR hi hj (q.val s)) := by
  classical
  obtain ⟨a, ha⟩ := KSeamMinimum.exists_seam_minimum hX hY i j hi hj hci hcj x y
  obtain ⟨p₀⟩ := normalizedSegmentOfCAT hX x (i a)
  obtain ⟨q₀⟩ := normalizedSegmentOfCAT hY (j a) y
  let p := GeodesicSegment.toUnitSegment p₀
  let q := GeodesicSegment.toUnitSegment q₀
  let L := toGlueL hi hj
  let R := toGlueR hi hj
  let d := dist x (i a)
  have hjoin : L (i a) = R (j a) := congrFun (toGlue_commute hi hj) a
  have htotal : dist (L x) (R y) = d + dist (j a) y := by
    rw [dist_toGlueL_toGlueR, dist_comm (j a) y]
    exact ha.symm
  let rightParam (t : ArcInterval (L x) (R y)) (ht : d ≤ (t : ℝ)) :
      ArcInterval (j a) y :=
    ⟨(t : ℝ) - d, sub_nonneg.mpr ht,
      (sub_le_iff_le_add).2 (by simpa only [htotal, add_comm] using t.property.2)⟩
  let r (t : ArcInterval (L x) (R y)) : GlueSpace hi hj :=
    if ht : (t : ℝ) ≤ d then
      L (p.val ⟨t, t.property.1, ht⟩)
    else
      R (q.val (rightParam t (le_of_not_ge ht)))
  have left (t : ArcInterval (L x) (R y)) (s : ArcInterval x (i a))
      (h : (t : ℝ) = (s : ℝ)) : r t = L (p.val s) := by
    have ht : (t : ℝ) ≤ d := h.trans_le s.property.2
    simp only [r, dite_eq_left ht]
    exact congrArg (L ∘ p.val) (Subtype.ext h)
  have right (t : ArcInterval (L x) (R y)) (s : ArcInterval (j a) y)
      (h : (t : ℝ) = d + (s : ℝ)) : r t = R (q.val s) := by
    by_cases ht : (t : ℝ) ≤ d
    · -- At the breakpoint, both formulas give the same seam point.
      have hs : (s : ℝ) = 0 := by linarith [s.property.1]
      have hs₀ : s = arcStart (j a) y := Subtype.ext hs
      have ht₁ : (t : ℝ) = (arcEnd x (i a) : ℝ) := by
        change (t : ℝ) = d
        linarith
      rw [left t _ ht₁, hs₀, p.property.2.2, q.property.2.1, hjoin]
    · simp only [r, dite_eq_right ht]
      apply congrArg (R ∘ q.val)
      apply Subtype.ext
      change (t : ℝ) - d = (s : ℝ)
      linarith
  have hstart : r (arcStart (L x) (R y)) = L x := by
    rw [left _ (arcStart x (i a)) rfl, p.property.2.1]
  have hend : r (arcEnd (L x) (R y)) = R y := by
    rw [right _ (arcEnd (j a) y) htotal, q.property.2.2]
  have hL : Isometry L := toGlueL_isometry hi hj
  have hR : Isometry R := toGlueR_isometry hi hj
  have upper {s t : ArcInterval (L x) (R y)} (hst : (s : ℝ) ≤ (t : ℝ)) :
      dist (r s) (r t) ≤ (t : ℝ) - (s : ℝ) := by
    by_cases ht : (t : ℝ) ≤ d
    · let s' : ArcInterval x (i a) := ⟨s, s.property.1, hst.trans ht⟩
      let t' : ArcInterval x (i a) := ⟨t, t.property.1, ht⟩
      rw [left s s' rfl, left t t' rfl, hL.dist_eq, p.property.1.dist_eq]
      change |(s : ℝ) - (t : ℝ)| ≤ _
      rw [abs_of_nonpos (sub_nonpos.mpr hst), neg_sub]
    · let t' := rightParam t (le_of_not_ge ht)
      have htt' : (t : ℝ) = d + (t' : ℝ) := by
        change (t : ℝ) = d + ((t : ℝ) - d)
        ring
      by_cases hs : (s : ℝ) ≤ d
      · let s' : ArcInterval x (i a) := ⟨s, s.property.1, hs⟩
        have hleft : dist (r s) (L (i a)) = d - (s : ℝ) := by
          rw [left s s' rfl, hL.dist_eq]
          calc
            dist (p.val s') (i a) = dist (p.val s') (p.val (arcEnd x (i a))) :=
              congrArg (dist (p.val s')) p.property.2.2.symm
            _ = d - (s : ℝ) := ?_
          rw [p.property.1.dist_eq]
          change |(s : ℝ) - d| = _
          rw [abs_of_nonpos (sub_nonpos.mpr hs), neg_sub]
        have hright : dist (R (j a)) (r t) = (t : ℝ) - d := by
          rw [right t t' htt', hR.dist_eq]
          calc
            dist (j a) (q.val t') = dist (q.val (arcStart (j a) y)) (q.val t') :=
              congrArg (fun z => dist z (q.val t')) q.property.2.1.symm
            _ = (t : ℝ) - d := ?_
          rw [q.property.1.dist_eq]
          change |0 - ((t : ℝ) - d)| = _
          rw [zero_sub, abs_neg, abs_of_nonneg t'.property.1]
        calc
          dist (r s) (r t) ≤ dist (r s) (L (i a)) + dist (L (i a)) (r t) :=
            dist_triangle _ _ _
          _ = (t : ℝ) - (s : ℝ) := by
            rw [hleft, hjoin, hright]
            ring
      · let s' := rightParam s (le_of_not_ge hs)
        have hss' : (s : ℝ) = d + (s' : ℝ) := by
          change (s : ℝ) = d + ((s : ℝ) - d)
          ring
        rw [right s s' hss', right t t' htt', hR.dist_eq, q.property.1.dist_eq]
        change |((s : ℝ) - d) - ((t : ℝ) - d)| ≤ _
        rw [show (s : ℝ) - d - ((t : ℝ) - d) = (s : ℝ) - (t : ℝ) by ring,
          abs_of_nonpos (sub_nonpos.mpr hst), neg_sub]
  have ordered {s t : ArcInterval (L x) (R y)} (hst : (s : ℝ) ≤ (t : ℝ)) :
      dist (r s) (r t) = dist s t := by
    change dist (r s) (r t) = |(s : ℝ) - (t : ℝ)|
    rw [abs_of_nonpos (sub_nonpos.mpr hst), neg_sub]
    refine le_antisymm (upper hst) ?_
    -- The endpoint distance equals the total parameter length. Bound the two
    -- outer legs from above in the triangle inequality to get the lower bound.
    have h₀ := upper (s := arcStart (L x) (R y)) s.property.1
    have h₁ := upper (t := arcEnd (L x) (R y)) t.property.2
    rw [hstart] at h₀
    rw [hend] at h₁
    change dist (L x) (r s) ≤ (s : ℝ) - 0 at h₀
    change dist (r t) (R y) ≤ dist (L x) (R y) - (t : ℝ) at h₁
    have hends : dist (L x) (R y) ≤
        dist (L x) (r s) + dist (r s) (r t) + dist (r t) (R y) :=
      (dist_triangle (L x) (r t) (R y)).trans
        (add_le_add_left (dist_triangle (L x) (r s) (r t)) _)
    linarith only [h₀, h₁, hends]
  have hiso : Isometry r := by
    refine Isometry.of_dist_eq fun s t => ?_
    rcases le_total (s : ℝ) (t : ℝ) with h | h
    · exact ordered h
    · rw [dist_comm (r s) (r t), dist_comm s t]
      exact ordered h
  exact ⟨a, p, q, ⟨r, hiso, hstart, hend⟩, htotal, left, right⟩

/-- Gluing CAT(0) pieces along a complete convex seam gives a geodesic space. -/
theorem geodesic : Geodesic (GlueSpace hi hj) := by
  apply SegmentLaws.geodesic_iff_normalized.mpr
  intro z w
  have cover (b : GlueSpace hi hj) :
      b ∈ range (toGlueL hi hj) ∪ range (toGlueR hi hj) := by
    rw [range_toGlueL_union_toGlueR]
    trivial
  have cross (x : X) (y : Y) :
      Nonempty (GeodesicSegment (toGlueL hi hj x) (toGlueR hi hj y)) := by
    obtain ⟨_, _, _, r, _⟩ := exists_cross_segment hX hY hi hj hci hcj x y
    exact ⟨r.normalize⟩
  rcases cover z with ⟨x, rfl⟩ | ⟨y, rfl⟩ <;>
    rcases cover w with ⟨x', rfl⟩ | ⟨y', rfl⟩
  · obtain ⟨p⟩ := normalizedSegmentOfCAT hX x x'
    exact ⟨mapIsometry (toGlueL_isometry hi hj) p⟩
  · exact cross x y'
  · obtain ⟨p⟩ := cross x' y
    exact ⟨reverse p⟩
  · obtain ⟨q⟩ := normalizedSegmentOfCAT hY y y'
    exact ⟨mapIsometry (toGlueR_isometry hi hj) q⟩

/-- The quotient distance is the intrinsic distance computed from curve lengths. -/
theorem lengthSpace : LengthSpace (GlueSpace hi hj) :=
  lengthSpace_of_geodesic (geodesic hX hY hi hj hci hcj)

end Geo05.KGlueJoins
