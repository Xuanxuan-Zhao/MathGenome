import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.SegmentLaws
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.Intrinsic
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.LengthLaws
import Mathlib.Tactic.Ring

/-! Length and midpoint properties of metric geodesics. -/

open Set unitInterval
open scoped ENNReal NNReal

namespace Geo05

universe u

variable {X : Type u} [MetricSpace X] {x y : X}

/-- The length of a normalized geodesic segment is its endpoint distance. -/
theorem curveLength_geodesicSegment (p : GeodesicSegment x y) :
    curveLength p.val.extend 0 1 = edist x y := by
  have hp : LipschitzOnWith (nndist x y) p.val.extend (Icc 0 1) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro s hs t ht
    rw [p.val.extend_apply hs, p.val.extend_apply ht, p.property, coe_nndist, mul_comm]
    rfl
  apply le_antisymm
  · simpa only [sub_zero, ENNReal.ofReal_one, mul_one, edist_nndist] using
      curveLength_le_of_lipschitzOnWith hp
  · simpa only [Path.extend_zero, Path.extend_one] using
      edist_le_curveLength p.val.extend (a := 0) (b := 1) zero_le_one

/-- The halfway point of any chosen segment is at half the endpoint distance from each end. -/
theorem geodesicSegment_midpoint (p : GeodesicSegment x y) (t : I) (ht : (t : ℝ) = 1 / 2) :
    dist x (p.val t) = dist x y / 2 ∧ dist (p.val t) y = dist x y / 2 := by
  constructor
  · rw [SegmentLaws.dist_source, ht]
    ring
  · rw [SegmentLaws.dist_target, ht]
    ring

/-- A geodesic metric space is a length space. -/
theorem lengthSpace_of_geodesic (h : Geodesic X) : LengthSpace X := by
  intro x y
  obtain ⟨p⟩ := SegmentLaws.geodesic_iff_normalized.mp h x y
  apply le_antisymm
  · have hp : IsCurve p.val.extend 0 1 := ⟨zero_le_one, p.val.continuous_extend.continuousOn⟩
    have hle := intrinsicDist_le_curveLength hp
    simpa only [Path.extend_zero, Path.extend_one, curveLength_geodesicSegment p] using hle
  · apply le_sInf
    rintro l ⟨a, b, γ, hγ, hx, hy, rfl⟩
    simpa only [hx, hy] using edist_le_curveLength γ hγ.1

/-- A geodesic metric space has exact midpoints. -/
theorem hasExactMidpoints_of_geodesic (h : Geodesic X) : HasExactMidpoints X := by
  intro x y
  obtain ⟨p⟩ := SegmentLaws.geodesic_iff_normalized.mp h x y
  let t : I := ⟨1 / 2, by norm_num⟩
  obtain ⟨hx, hy⟩ := geodesicSegment_midpoint p t rfl
  exact ⟨p.val t, le_rfl, by rw [hx, add_zero], by rw [hy, add_zero]⟩

end Geo05
