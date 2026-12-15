import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.HCompactEndpoint
import Mathlib.Topology.Metrizable.Basic

/-! The interior and the boundary of the pointed compactification in D01.04. -/

namespace Geo05.OpenDenseSpec

open Filter TopologicalSpace
open scoped Topology

universe u

def preimage_range_ofPoint : Prop :=
  ∀ {X : Type u} [MetricSpace X] (o : X),
    EndpointSpaceSpec.endpoint ⁻¹'
      Set.range (EndpointSpaceSpec.ofPoint (o := o)) =
        {p : StoppedPathSpec.StoppedPath o | StoppedPathSpec.length p ≠ ⊤}

/-- The point inclusion induces the original topology and has open image. -/
def ofPoint_isOpenEmbedding : Prop :=
  ∀ {X : Type u} [MetricSpace X] [ProperSpace X] {o : X} {τ : ℝ},
    SegmentSpec.Geodesic X → HTripodSpec.UniformTripodFiberBound X τ →
    @Topology.IsOpenEmbedding _ _ inferInstance (EndpointSpaceSpec.topology o)
      (EndpointSpaceSpec.ofPoint (o := o))

/-- The points on a based ray converge to its class as arclength tends to infinity. -/
def tendsto_ofPoint_ray : Prop :=
  ∀ {X : Type u} [MetricSpace X] {o : X} (r : SegmentSpec.GeodesicRay o),
    letI : TopologicalSpace (EndpointSpaceSpec.EndpointSpace o) := EndpointSpaceSpec.topology o
    Tendsto (fun t => EndpointSpaceSpec.ofPoint (r.val t)) atTop
      (𝓝 (EndpointSpaceSpec.ofBoundary (RayClassSpec.rayClass r)))

def ofPoint_denseRange : Prop :=
  ∀ {X : Type u} [MetricSpace X] (o : X),
    letI : TopologicalSpace (EndpointSpaceSpec.EndpointSpace o) := EndpointSpaceSpec.topology o
    DenseRange (EndpointSpaceSpec.ofPoint (o := o))

/-- Ray classes, with the subspace topology, form a compact metrizable Hausdorff space. -/
def boundary_compactHausdorffMetrizable : Prop :=
  ∀ {X : Type u} [MetricSpace X] [ProperSpace X] (o : X) {τ : ℝ},
    SegmentSpec.Geodesic X → HTripodSpec.UniformTripodFiberBound X τ →
    letI : TopologicalSpace (RayClassSpec.RayBoundary o) := EndpointSpaceSpec.boundaryTopology o
    CompactSpace (RayClassSpec.RayBoundary o) ∧ T2Space (RayClassSpec.RayBoundary o) ∧
      MetrizableSpace (RayClassSpec.RayBoundary o)

end Geo05.OpenDenseSpec
