import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.KFlatBridge
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.SegmentLaws
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.KSplitBound
import Batteries.Tactic.OpenPrivate
import Mathlib.Topology.Order.DenselyOrdered

/-! The diagonal bound for a split geodesic triangle. -/

set_option autoImplicit false

open unitInterval
open scoped Topology
open LinearAlgebraicGroups.Geometry (EuclideanPlane IsComparisonTriangle
  exists_comparisonTriangle)
open LinearAlgebraicGroups.Geometry.GeodesicSegment (reverse)
open private affine_dist_sq from
  MathGenome.Internal.LinearAlgebraicGroups.LinearAlgebraicGroups.Geometry.CAT0Comparison

namespace Geo05.KSplitBound

open SplitBoundSpec (triangle firstTriangle secondTriangle)

universe u
variable {X : Type u} [MetricSpace X]

private theorem vertex_sq_le {a b c : X}
    (ab : GeodesicSegment a b) (bc : GeodesicSegment b c) (ca : GeodesicSegment c a)
    (h : UpperComparison 0 (triangle ab bc ca)) (t : I) :
    dist c (ab.val t) ^ 2 ≤
      (1 - (t : ℝ)) * dist c a ^ 2 + (t : ℝ) * dist c b ^ 2 -
        (t : ℝ) * (1 - (t : ℝ)) * dist a b ^ 2 := by
  obtain ⟨w, hw⟩ := exists_comparisonTriangle (triangle ab bc ca).v
  have hcmp := (KFlatBridge.upperComparison_zero_iff _).mp h w hw 2 0 0 t
  change dist (ca.val 0) (ab.val t) ≤
    dist ((1 - (0 : ℝ)) • w 2 + (0 : ℝ) • w 0)
      ((1 - (t : ℝ)) • w 0 + (t : ℝ) • w 1) at hcmp
  simp only [Path.source, sub_zero, one_smul, zero_smul, add_zero] at hcmp
  have hsq := (sq_le_sq₀ dist_nonneg dist_nonneg).mpr hcmp
  rw [affine_dist_sq, hw 2 0, hw 2 1, hw 0 1] at hsq
  exact hsq

/-- The weighted squared distances to two endpoints are bounded below
by the value at the corresponding point of the side. -/
private theorem weighted_sq_lower (s L A B : ℝ) (hs : 0 ≤ s) (hs' : s ≤ 1)
    (hL : 0 ≤ L) (h : L ≤ A + B) :
    s * (1 - s) * L ^ 2 ≤ (1 - s) * A ^ 2 + s * B ^ 2 := by
  have hx := mul_nonneg (sub_nonneg.mpr hs') (sq_nonneg (A - s * L))
  have hy := mul_nonneg hs (sq_nonneg (B - (1 - s) * L))
  have hsum := mul_nonneg (mul_nonneg (mul_nonneg hs (sub_nonneg.mpr hs')) hL)
    (sub_nonneg.mpr h)
  nlinarith only [hx, hy, hsum]

/-- In any planar comparison triangle, the length of the dividing segment is
bounded above by the distance to the corresponding point on the model side. -/
theorem diagonal_sq_le {x y p : X}
    (xy : GeodesicSegment x y) (yp : GeodesicSegment y p) (px : GeodesicSegment p x)
    (s : I) (pz : GeodesicSegment p (xy.val s))
    (hx : UpperComparison 0 (firstTriangle xy s px pz))
    (hy : UpperComparison 0 (secondTriangle xy s yp pz))
    (w : Fin 3 → EuclideanPlane) (hw : IsComparisonTriangle ![x, y, p] w) :
    dist p (xy.val s) ^ 2 ≤
      dist (w 2) ((1 - (s : ℝ)) • w 0 + (s : ℝ) • w 1) ^ 2 := by
  rw [affine_dist_sq, hw 2 0, hw 2 1, hw 0 1]
  let z := xy.val s
  let L := dist x y
  let m := dist z p
  let F := (1 - (s : ℝ)) * dist p x ^ 2 + (s : ℝ) * dist p y ^ 2 -
    (s : ℝ) * (1 - (s : ℝ)) * L ^ 2
  change dist p z ^ 2 ≤ F
  rw [dist_comm p z]
  change m ^ 2 ≤ F
  have hstart : dist x z = (s : ℝ) * L := SegmentLaws.dist_source xy s
  have hend : dist y z = (1 - (s : ℝ)) * L := by
    rw [dist_comm y z]
    exact SegmentLaws.dist_target xy s
  have bound (t : I) (ht : 0 < (t : ℝ)) : m ^ 2 ≤ F + (t : ℝ) * m ^ 2 := by
    let q := (reverse pz).val t
    have hxq := vertex_sq_le (reverse pz) px _ hx t
    have hyq := vertex_sq_le (reverse pz) (reverse yp) _ hy t
    change dist x q ^ 2 ≤
      (1 - (t : ℝ)) * dist x z ^ 2 + (t : ℝ) * dist x p ^ 2 -
        (t : ℝ) * (1 - (t : ℝ)) * m ^ 2 at hxq
    change dist y q ^ 2 ≤
      (1 - (t : ℝ)) * dist y z ^ 2 + (t : ℝ) * dist y p ^ 2 -
        (t : ℝ) * (1 - (t : ℝ)) * m ^ 2 at hyq
    rw [hstart, dist_comm x p] at hxq
    rw [hend, dist_comm y p] at hyq
    have hlow := weighted_sq_lower (s : ℝ) L (dist x q) (dist y q) s.2.1 s.2.2
      dist_nonneg (by simpa only [dist_comm q y] using dist_triangle x q y)
    have hupper := add_le_add (mul_le_mul_of_nonneg_left hxq (sub_nonneg.mpr s.2.2))
      (mul_le_mul_of_nonneg_left hyq s.2.1)
    have htbound : 0 ≤ (t : ℝ) * (F + (t : ℝ) * m ^ 2 - m ^ 2) := by
      dsimp only [F]
      nlinarith only [hlow, hupper]
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right htbound ht)
  -- The positive fractions approaching the split point give the desired bound.
  have hc : Continuous (fun t : ℝ => F + t * m ^ 2) :=
    continuous_const.add (continuous_id.mul continuous_const)
  have hlim : m ^ 2 ≤ F + (0 : ℝ) * m ^ 2 := by
    apply ge_of_tendsto (hc.continuousAt.continuousWithinAt (s := Set.Ioi 0))
    filter_upwards [Ioc_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with t ht
    exact bound ⟨t, ht.1.le, ht.2⟩ ht.1
  simpa only [zero_mul, add_zero] using hlim

end Geo05.KSplitBound
