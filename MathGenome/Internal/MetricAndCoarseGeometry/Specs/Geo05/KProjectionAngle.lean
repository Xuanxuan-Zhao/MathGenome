import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.KGerms
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.KProjection

/-! The joint CAT(0) angle and the angle bound for convex projection. -/

set_option autoImplicit false

namespace Geo05.ProjectionAngleSpec

open GermSpec
open LinearAlgebraicGroups.Geometry.ProjectionSpec (alexandrovAngleValue)

universe u

/-- The joint arclength limit agrees with the Alexandrov angle computed at
positive fractions of the two segment lengths. -/
def hasGermAngle_alexandrovAngle : Prop :=
  ∀ {X : Type u} [MetricSpace X] {p : X}, ComparisonSpec.cat 0 X →
    ∀ (a b : GermRepresentative p) (α : SegmentSpec.GeodesicSegment p a.endpoint)
      (β : SegmentSpec.GeodesicSegment p b.endpoint),
      HasGermAngle 0 a.toGerm b.toGerm (alexandrovAngleValue α β) ∧
        germAngle 0 a.toGerm b.toGerm = alexandrovAngleValue α β

/-- Every pair of nonconstant geodesic germs in a CAT(0) space has a joint angle. -/
def exists_germAngle : Prop :=
  ∀ {X : Type u} [MetricSpace X] {p : X}, ComparisonSpec.cat 0 X →
    ∀ g h : GeodesicGerm p, ∃ θ : ℝ, HasGermAngle 0 g h θ

/-- At the projection point, the germs toward the input and toward a distinct
point of the convex set make at least a right angle. -/
def pi_div_two_le_germAngle_nearestPoint : Prop :=
  ∀ {X : Type u} [MetricSpace X] {C : Set X}, ComparisonSpec.cat 0 X →
    ∀ [CompleteSpace C], C.Nonempty → SegmentSpec.GeodesicConvex C →
      ∀ (x : X) {q : X}, q ∈ C →
        let p := ProjectionSpec.projectionValue C x
        ∀ (hx : x ≠ p) (hq : q ≠ p)
          (a : SegmentSpec.UnitSegment p x) (b : SegmentSpec.UnitSegment p q),
          Real.pi / 2 ≤ germAngle 0
            (GermRepresentative.toGerm ⟨x, dist_pos.mpr hx.symm, a⟩)
            (GermRepresentative.toGerm ⟨q, dist_pos.mpr hq.symm, b⟩)

end Geo05.ProjectionAngleSpec
