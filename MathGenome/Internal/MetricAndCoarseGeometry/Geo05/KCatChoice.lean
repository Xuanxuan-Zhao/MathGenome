import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.KCatCriterion
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.KCatChoice

/-! The CAT(0) criterion using one segment per pair of endpoints. -/

set_option autoImplicit false

open unitInterval

namespace Geo05.KCatChoice

open KCatChoiceSpec (SegmentSquaredDistanceComparison)
open LinearAlgebraicGroups.Geometry.GeodesicSegment (dist_source dist_target)

universe u

variable {X : Type u} [MetricSpace X]

/-- Comparing to a point at the same fraction of a competing segment forces equality. -/
theorem eq_of_segmentSquaredDistanceComparison {a b : X} (p : GeodesicSegment a b)
    (hp : SegmentSquaredDistanceComparison p) (q : GeodesicSegment a b) : q = p := by
  apply Subtype.ext
  apply Path.ext
  funext t
  apply dist_eq_zero.mp
  have h := hp (q.val t) t
  rw [dist_comm (q.val t) a, dist_source q t, dist_target q t] at h
  have hzero : (1 - (t : ℝ)) * ((t : ℝ) * dist a b) ^ 2 +
      (t : ℝ) * ((1 - (t : ℝ)) * dist a b) ^ 2 -
        (t : ℝ) * (1 - (t : ℝ)) * dist a b ^ 2 = 0 := by ring
  rw [hzero] at h
  nlinarith only [h, dist_nonneg (x := q.val t) (y := p.val t)]

/-- One segment satisfying squared-distance comparison for each pair suffices for CAT(0). -/
theorem cat_zero_of_exists_segmentSquaredDistanceComparison
    (h : ∀ a b : X, ∃ p : GeodesicSegment a b, SegmentSquaredDistanceComparison p) :
    CAT 0 X := by
  have hg : Geodesic X := geodesic_iff_normalized.mpr fun a b =>
    (h a b).elim fun p _ => ⟨p⟩
  apply (KCatCriterion.cat_zero_iff_squaredDistanceComparison hg).mpr
  intro z a b q t
  obtain ⟨p, hp⟩ := h a b
  rw [eq_of_segmentSquaredDistanceComparison p hp q]
  exact hp z t

end Geo05.KCatChoice
