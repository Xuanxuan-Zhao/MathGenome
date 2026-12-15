import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.KComparison
import MathGenome.Internal.LinearAlgebraicGroups.Specs.LinearAlgebraicGroups.Geometry.Projection

/-! Nearest-point projection onto a nonempty complete convex subset of a CAT(0) space. -/

set_option autoImplicit false

namespace Geo05.ProjectionSpec

open LinearAlgebraicGroups.Geometry.ProjectionSpec (nearestPointType nearestPointValue)

universe u

variable {X : Type u} [MetricSpace X]

/-- The canonical nearest-point map uses the existing MathGenome choice. -/
def projectionType := nearestPointType.{u}

noncomputable abbrev projectionValue (C : Set X) (x : X) : X :=
  nearestPointValue C x

/-- Each point of the ambient space has a unique distance minimizer in the subset. -/
def existsUnique_nearestPoint : Prop :=
  ∀ {X : Type u} [MetricSpace X] {C : Set X}, ComparisonSpec.cat 0 X →
    ∀ [CompleteSpace C], C.Nonempty → SegmentSpec.GeodesicConvex C → ∀ x : X,
      ∃! p : X, p ∈ C ∧ ∀ q ∈ C, dist x p ≤ dist x q

/-- The projection takes each point to its distance minimizer in the subset. -/
def isNearestPoint_nearestPoint : Prop :=
  ∀ {X : Type u} [MetricSpace X] {C : Set X}, ComparisonSpec.cat 0 X →
    ∀ [CompleteSpace C], C.Nonempty → SegmentSpec.GeodesicConvex C → ∀ x : X,
      projectionValue C x ∈ C ∧ ∀ q ∈ C, dist x (projectionValue C x) ≤ dist x q

/-- The squared distance bounds the sum of the two squared distances through the projection. -/
def dist_sq_add_dist_nearestPoint_sq_le : Prop :=
  ∀ {X : Type u} [MetricSpace X] {C : Set X}, ComparisonSpec.cat 0 X →
    ∀ [CompleteSpace C], C.Nonempty → SegmentSpec.GeodesicConvex C →
      ∀ (x : X) {q : X}, q ∈ C →
        dist x (projectionValue C x) ^ 2 + dist (projectionValue C x) q ^ 2 ≤ dist x q ^ 2

/-- Projection is 1-Lipschitz with the ambient metric. -/
def lipschitzWith_nearestPoint : Prop :=
  ∀ {X : Type u} [MetricSpace X] {C : Set X}, ComparisonSpec.cat 0 X →
    ∀ [CompleteSpace C], C.Nonempty → SegmentSpec.GeodesicConvex C →
      LipschitzWith 1 (projectionValue C)

end Geo05.ProjectionSpec
