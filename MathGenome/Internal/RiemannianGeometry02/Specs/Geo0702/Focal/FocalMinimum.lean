import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Focal.FocalData

set_option autoImplicit false

namespace Specs.Geo0702.Focal.FocalMinimum

open Set
open SmoothManifolds.ModelData SmoothManifolds.AtlasData
open P202.MetricData
open Specs.Geo0702.Focal.FocalData

universe u

/-- Each perpendicular terminal value on a focal-free segment determines a unique
normal submanifold Jacobi field. This field strictly minimizes the diagonal of
the submanifold index form among distinct admissible fields with that value. -/
def FocalMinimum : Prop :=
  ∀ {n m : ℕ} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
    {S : SmoothManifold n .euclidean M} {T : SmoothManifold m .euclidean N}
    {f : M → N} {g : RiemannianMetric S} {h : RiemannianMetric T}
    {D : EmbeddedSubmanifold S T f g h} {b : ℝ} (c : NormalSegment D b),
    (∀ t : Icc (0 : ℝ) b, 0 < t.val → ¬ c.IsFocalAt t) →
    ∀ z : c.radialPerpendicular c.segment.right,
      ∃ U : c.admissibleFields,
        c.IsNormalJacobi U.val.val ∧ U.val.val c.segment.right = z.val ∧
        (∀ J : c.segment.Field, c.IsNormalJacobi J → J c.segment.right = z.val →
          J = U.val.val) ∧
        (∀ W : c.admissibleFields, W.val.val c.segment.right = z.val → W ≠ U →
          c.focalIndexForm U U < c.focalIndexForm W W)

end Specs.Geo0702.Focal.FocalMinimum
