import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.KFlatBridge
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.SegmentLaws

/-! The diagonal estimate for a Euclidean comparison triangle split along one side. -/

set_option autoImplicit false

open unitInterval
open LinearAlgebraicGroups.Geometry (EuclideanPlane IsComparisonTriangle)
open LinearAlgebraicGroups.Geometry.GeodesicSegment (reverse subpath)

namespace Geo05.SplitBoundSpec

open SegmentSpec

universe u
variable {X : Type u} [MetricSpace X]

/-- Assemble an ordered triangle from its three chosen cyclic sides. -/
def triangle {a b c : X}
    (ab : GeodesicSegment a b) (bc : GeodesicSegment b c) (ca : GeodesicSegment c a) :
    GeodesicTriangle X :=
  ⟨![a, b, c], Fin.cases ab (Fin.cases bc (Fin.cases ca (fun i => Fin.elim0 i)))⟩

/-- The first small triangle, in cyclic order (z,p,x). -/
def firstTriangle {x y p : X} (xy : GeodesicSegment x y) (s : I)
    (px : GeodesicSegment p x) (pz : GeodesicSegment p (xy.val s)) :
    GeodesicTriangle X :=
  triangle (reverse pz) px (by simpa only [Path.source] using subpath xy 0 s)

/-- The second small triangle, in cyclic order (z,p,y). -/
def secondTriangle {x y p : X} (xy : GeodesicSegment x y) (s : I)
    (yp : GeodesicSegment y p) (pz : GeodesicSegment p (xy.val s)) :
    GeodesicTriangle X :=
  triangle (reverse pz) (reverse yp) (by simpa only [Path.target] using subpath xy 1 s)

/-- The chosen dividing segment is no longer than its planar counterpart. -/
def diagonal_sq_le : Prop :=
  ∀ {X : Type u} [MetricSpace X] {x y p : X}
    (xy : GeodesicSegment x y) (yp : GeodesicSegment y p) (px : GeodesicSegment p x)
    (s : I) (pz : GeodesicSegment p (xy.val s)),
    ComparisonSpec.upperComparison 0 (firstTriangle xy s px pz) →
    ComparisonSpec.upperComparison 0 (secondTriangle xy s yp pz) →
    ∀ (w : Fin 3 → EuclideanPlane), IsComparisonTriangle ![x, y, p] w →
      dist p (xy.val s) ^ 2 ≤
        dist (w 2) ((1 - (s : ℝ)) • w 0 + (s : ℝ) • w 1) ^ 2

end Geo05.SplitBoundSpec
