import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Focal.RauchLength
import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.C0211

set_option autoImplicit false

noncomputable section

namespace Specs.Geo0702.Focal.RauchScalar

open Set SmoothManifolds.AtlasData P202.MetricData
open Specs.Geo0702.Focal.FocalData Specs.Geo0702.Focal.RauchData
open Specs.Geo0702.Focal.RauchLength

universe u

/-- The scalar Jacobi factor with initial value one and initial derivative `-a`. -/
def scalarFactor (k a t : ℝ) : ℝ :=
  deriv (P202.ConstantCurvaturePolarData.s k) t - a * P202.ConstantCurvaturePolarData.s k t

/-- The radial sectional curvature bound and the initial shape bound give a
lower bound on the length of every normal submanifold Jacobi field. -/
def RauchScalar : Prop :=
  ∀ {n m : ℕ} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
    {S : SmoothManifold n .euclidean M} {T : SmoothManifold m .euclidean N}
    {f : M → N} {g : RiemannianMetric S} {h : RiemannianMetric T}
    {D : EmbeddedSubmanifold S T f g h} {b : ℝ} (c : NormalSegment D b) (k a : ℝ),
    (∀ t (x : c.radialPerpendicular t), radialPairing c t x x = 1 →
      radialCurvature c t x ≤ k) →
    (∀ x ∈ initialTangentSpace c,
      initialShape c x ≤ a * radialPairing c c.segment.left x x) →
    (∀ t ∈ Icc (0 : ℝ) b, 0 < scalarFactor k a t) →
    ∀ (J : c.segment.Field), c.IsNormalJacobi J →
    ∀ t, scalarFactor k a t.val * fieldLength c J c.segment.left ≤ fieldLength c J t

/-- The singleton interval, using the initial value of a field on a segment
carrying its initial Jacobi jet. -/
def RauchScalarAtZero : Prop :=
  ∀ {n m : ℕ} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
    {S : SmoothManifold n .euclidean M} {T : SmoothManifold m .euclidean N}
    {f : M → N} {g : RiemannianMetric S} {h : RiemannianMetric T}
    {D : EmbeddedSubmanifold S T f g h} {b : ℝ} (c : NormalSegment D b) (k a : ℝ),
    ∀ (J : c.segment.Field), c.IsNormalJacobi J →
    ∀ t : Icc (0 : ℝ) 0,
      scalarFactor k a t.val * fieldLength c J c.segment.left ≤ fieldLength c J c.segment.left

end Specs.Geo0702.Focal.RauchScalar
