import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Geometry.LengthDistance
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Geometry.CompleteExponentialMinimizers

/-! C01.01 uses the canonical positive-definite tangent metric and compact-interval
curves. The componentwise results allow both Euclidean and half-space charts. -/

set_option autoImplicit false

namespace Geo0701.Specs.C0101

open SmoothManifolds (ModelKind)
open SmoothManifolds.AtlasData SmoothManifolds.TangentData
open P202.MetricData P202.CompleteExponentialData

universe u

def tangent_norm_formula : Prop :=
  ∀ {n : ℕ} {kind : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n kind M} (g : RiemannianMetric S)
    (p : M) (v : TangentSpace S p),
    tangentNorm g p v = Real.sqrt (pairing g p v v)

/-- Metric existence, immersion pullback, preservation of length by local
isometries, and the finite length metric on every connected component. -/
def metric_distance : Prop :=
  P202Specs.Geometry.LengthDistance.metric_distanceType.{u}

/-- The intrinsic speed on each compact interval is integrable and its
integral is the length. -/
def length_formula : Prop :=
  P202Specs.Geometry.MetricFoundation.speed_integrableType.{u} ∧
    P202Specs.Geometry.MetricFoundation.length_formulaType.{u}

/-- On a connected boundaryless manifold the same infimum gives a metric
directly on the ambient type with its original topology. -/
def lengthDistance_metric : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] [PreconnectedSpace M]
    {S : SmoothManifold n .euclidean M} (g : RiemannianMetric S),
    ∃ d : MetricSpace M,
      d.toUniformSpace.toTopologicalSpace = (inferInstance : TopologicalSpace M) ∧
      ∀ p q, @dist _ d.toDist p q = lengthDistance g p q

def lengthDistance_continuous : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] [PreconnectedSpace M]
    {S : SmoothManifold n .euclidean M} (g : RiemannianMetric S),
    Continuous (fun z : M × M => lengthDistance g z.1 z.2)

end Geo0701.Specs.C0101
