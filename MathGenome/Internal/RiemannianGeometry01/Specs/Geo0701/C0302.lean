import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Geometry.CompleteLocalIsometry

set_option autoImplicit false

namespace Geo0701Specs.C0302

open SmoothManifolds.AtlasData P202.MetricData P202.CompletenessData
  P202.CompleteLocalIsometryData P202.CoveringMetricData

universe u

/-- A local isometry from a complete connected source to a connected target
is a surjective covering with smooth sheets. -/
def completeLocalIsometryType : Prop :=
  ∀ {n m : ℕ} {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [ConnectedSpace X] [ConnectedSpace Y]
    (S : SmoothManifold n .euclidean X) (T : SmoothManifold m .euclidean Y)
    (g : RiemannianMetric S) (h : RiemannianMetric T) (f : X → Y),
    IsLocalIsometry g h f → LengthMetricComplete g →
      P202Specs.Topology.Covering f ∧
      ∀ y : Y, ∃ U : Set Y, y ∈ U ∧ SmoothEvenlyCovered S T f U

/-- The differential of a smooth covering projection pulls back the base
metric to a Riemannian metric that is complete on each connected component. -/
def coveringCompleteType : Prop :=
  ∀ {n : ℕ} {E B : Type u} [TopologicalSpace E] [TopologicalSpace B]
    (T : SmoothManifold n .euclidean E) (S : SmoothManifold n .euclidean B)
    (p : E → B) (hp : SmoothCovering T S p) (g : RiemannianMetric S),
    ComponentwiseComplete g →
      ∃ h : RiemannianMetric T, IsLocalIsometry h g p ∧
        (∀ x v w, pairing h x v w = pairing g (p x)
          (SmoothManifolds.differential T S p hp.2.1 x v)
          (SmoothManifolds.differential T S p hp.2.1 x w)) ∧
        ComponentwiseComplete h

end Geo0701Specs.C0302
