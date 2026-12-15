import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.KComparison

/-! Uniqueness, distance convexity, and inheritance for CAT(0) spaces. -/

set_option autoImplicit false

open unitInterval

namespace Geo05.KConvexitySpec

universe u

/-- Every ordered pair of points in a CAT(0) space determines a unique segment. -/
def uniquelyGeodesic : Prop :=
  ∀ {X : Type u} [MetricSpace X], ComparisonSpec.cat 0 X →
    ∀ a b : X, Nonempty (SegmentSpec.GeodesicSegment a b) ∧
      Subsingleton (SegmentSpec.GeodesicSegment a b)

/-- Distance between corresponding points is bounded by affine interpolation
of the two distances between corresponding endpoints. -/
def distAlongSegments : Prop :=
  ∀ {X : Type u} [MetricSpace X], ComparisonSpec.cat 0 X →
    ∀ {a b c d : X} (p : SegmentSpec.GeodesicSegment a b)
      (q : SegmentSpec.GeodesicSegment c d) (t : I),
      dist (p.val t) (q.val t) ≤ (1 - (t : ℝ)) * dist a c + (t : ℝ) * dist b d

/-- A geodesically convex subset with its restricted metric is CAT(0). -/
def convexSubtype : Prop :=
  ∀ {X : Type u} [MetricSpace X], ComparisonSpec.cat 0 X →
    ∀ {C : Set X}, SegmentSpec.GeodesicConvex C → ComparisonSpec.cat 0 C

end Geo05.KConvexitySpec
