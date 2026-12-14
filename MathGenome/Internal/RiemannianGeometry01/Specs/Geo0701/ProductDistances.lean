import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.RealProduct
import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.C0101
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Geometry.MetricGeodesicCompleteness

set_option autoImplicit false

namespace Geo0701Specs.ProductDistances

open SmoothManifolds.AtlasData
open P202.MetricData P202.CompleteExponentialData P202.CompletenessData

universe u

/-- Connectedness descends along the projection to the manifold factor. -/
def connected_factor : Prop :=
  ∀ {m : ℕ} {N : Type u} [TopologicalSpace N] [ConnectedSpace (ℝ × N)]
    {S : SmoothManifold m .euclidean N} {g : RiemannianMetric S}
    {P : SmoothManifold (1 + m) .euclidean (ℝ × N)} {h : RiemannianMetric P},
    RealProduct.realProductValue S g P h → ConnectedSpace N

/-- Both factor projections decrease intrinsic length distance. -/
def projection_distances : Prop :=
  ∀ {m : ℕ} {N : Type u} [TopologicalSpace N] [ConnectedSpace N]
    {S : SmoothManifold m .euclidean N} {g : RiemannianMetric S}
    {P : SmoothManifold (1 + m) .euclidean (ℝ × N)} {h : RiemannianMetric P},
    RealProduct.realProductValue S g P h →
    ∀ p q : ℝ × N,
      |p.1 - q.1| ≤ lengthDistance h p q ∧
      lengthDistance g p.2 q.2 ≤ lengthDistance h p q

/-- On each fixed-factor slice the distance is exactly the surviving factor distance. -/
def slice_distances : Prop :=
  ∀ {m : ℕ} {N : Type u} [TopologicalSpace N] [ConnectedSpace N]
    {S : SmoothManifold m .euclidean N} {g : RiemannianMetric S}
    {P : SmoothManifold (1 + m) .euclidean (ℝ × N)} {h : RiemannianMetric P},
    RealProduct.realProductValue S g P h →
    (∀ (y : N) (s t : ℝ), lengthDistance h (s, y) (t, y) = |s - t|) ∧
    (∀ (t : ℝ) (y z : N), lengthDistance h (t, y) (t, z) = lengthDistance g y z)

/-- The complete connected product has a complete manifold factor. -/
def complete_factor : Prop :=
  ∀ {m : ℕ} {N : Type u} [TopologicalSpace N] [ConnectedSpace (ℝ × N)]
    {S : SmoothManifold m .euclidean N} {g : RiemannianMetric S}
    {P : SmoothManifold (1 + m) .euclidean (ℝ × N)} {h : RiemannianMetric P},
    RealProduct.realProductValue S g P h → LengthMetricComplete h → LengthMetricComplete g

end Geo0701Specs.ProductDistances
