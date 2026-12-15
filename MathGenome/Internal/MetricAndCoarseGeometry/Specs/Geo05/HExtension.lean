import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.HBoundaryMap
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.HEndpointSpace

/-! Boundary continuity and the topological embedding in D01.05. -/

namespace Geo05.ExtensionSpec

open EndpointSpaceSpec (EndpointSpace ofPoint ofBoundary)
open RayClassSpec (RayBoundary)
open HSlimSpec (Hyperbolic)
open BoundaryMapSpec (IsBoundaryMap)
open Specs.Geo05 (IsQuasiIsometricEmbedding)

universe u v

/-- The set map on the compactifications combines the given interior map and
its boundary map. -/
def extendToEndpointsType :=
  ∀ {X : Type u} {Y : Type v} [MetricSpace X] [MetricSpace Y] {o : X} {p : Y},
    (X → Y) → (RayBoundary o → RayBoundary p) → EndpointSpace o → EndpointSpace p

def extendToEndpoints : extendToEndpointsType.{u, v} :=
  fun f F x => match x with
  | .ofPoint y => ofPoint (f y)
  | .ofBoundary b => ofBoundary (F b)

def continuousAt_boundary : Prop :=
  ∀ {X : Type u} {Y : Type v} [MetricSpace X] [MetricSpace Y] [ProperSpace X] [ProperSpace Y]
    {f : X → Y} {o : X} {p : Y} {F : RayBoundary o → RayBoundary p},
    Hyperbolic X → Hyperbolic Y → IsQuasiIsometricEmbedding f → IsBoundaryMap f F →
    letI := EndpointSpaceSpec.topology o
    letI := EndpointSpaceSpec.topology p
    ∀ b : RayBoundary o, ContinuousAt (extendToEndpoints f F) (ofBoundary b)

def boundaryMap_isEmbedding : Prop :=
  ∀ {X : Type u} {Y : Type v} [MetricSpace X] [MetricSpace Y] [ProperSpace X] [ProperSpace Y]
    {f : X → Y} {o : X} {p : Y} {F : RayBoundary o → RayBoundary p},
    Hyperbolic X → Hyperbolic Y → IsQuasiIsometricEmbedding f → IsBoundaryMap f F →
    letI := EndpointSpaceSpec.boundaryTopology o
    letI := EndpointSpaceSpec.boundaryTopology p
    Topology.IsEmbedding F

end Geo05.ExtensionSpec
