import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Focal.FocalData

set_option autoImplicit false

namespace Specs.Geo0702.Focal.FocalPositivity

open Set
open SmoothManifolds.ModelData SmoothManifolds.AtlasData
open P202.MetricData
open Specs.Geo0702.Focal.FocalData

universe u

/-- In the absence of focal parameters, the submanifold index form is
positive definite on admissible fields with zero terminal value. -/
def FocalPositivity : Prop :=
  ∀ {n m : ℕ} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
    {S : SmoothManifold n .euclidean M} {T : SmoothManifold m .euclidean N}
    {f : M → N} {g : RiemannianMetric S} {h : RiemannianMetric T}
    {D : EmbeddedSubmanifold S T f g h} {b : ℝ} (c : NormalSegment D b),
    (∀ t : Icc (0 : ℝ) b, 0 < t.val → ¬ c.IsFocalAt t) →
    ∀ W : c.admissibleFields, W.val.val c.segment.right = 0 → W ≠ 0 →
      0 < c.focalIndexForm W W

end Specs.Geo0702.Focal.FocalPositivity
