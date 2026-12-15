import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.KFlatBridge
import MathGenome.Internal.LinearAlgebraicGroups.LinearAlgebraicGroups.Geometry.CAT0Comparison

/-! Segment uniqueness and convexity in CAT(0) spaces. -/

set_option autoImplicit false

open unitInterval
open LinearAlgebraicGroups.Geometry (CAT0)

namespace Geo05.KConvexity

universe u

variable {X : Type u} [MetricSpace X]

/-- Every ordered pair of points in a CAT(0) space has exactly one normalized segment. -/
theorem uniquelyGeodesic (h : CAT 0 X) (a b : X) :
    Nonempty (GeodesicSegment a b) ∧ Subsingleton (GeodesicSegment a b) := by
  have hcat : CAT0 X := (KFlatBridge.cat0_iff X).mpr ⟨⟨a⟩, h⟩
  exact ⟨hcat.1.2 a b, hcat.uniquelyGeodesic.2 a b⟩

/-- The distance between corresponding points on two segments is bounded by
the affine interpolation of the endpoint distances. -/
theorem distAlongSegments (h : CAT 0 X) {a b c d : X}
    (p : GeodesicSegment a b) (q : GeodesicSegment c d) (t : I) :
    dist (p.val t) (q.val t) ≤ (1 - (t : ℝ)) * dist a c + (t : ℝ) * dist b d := by
  have hcat : CAT0 X := (KFlatBridge.cat0_iff X).mpr ⟨⟨a⟩, h⟩
  exact hcat.distAlongSegments p q t

/-- A geodesically convex subset of a CAT(0) space is CAT(0) with its restricted metric. -/
theorem convexSubtype (h : CAT 0 X) {C : Set X} (hc : GeodesicConvex C) : CAT 0 C := by
  by_cases hn : C.Nonempty
  · obtain ⟨x, hx⟩ := hn
    have hcat : CAT0 X := (KFlatBridge.cat0_iff X).mpr ⟨⟨x⟩, h⟩
    exact ((KFlatBridge.cat0_iff C).mp (hcat.convexSubtype ⟨x, hx⟩ hc)).2
  · refine ⟨fun a _ _ => (hn ⟨a.val, a.property⟩).elim, ?_⟩
    intro T _
    exact (hn ⟨(T.v 0).val, (T.v 0).property⟩).elim

end Geo05.KConvexity
