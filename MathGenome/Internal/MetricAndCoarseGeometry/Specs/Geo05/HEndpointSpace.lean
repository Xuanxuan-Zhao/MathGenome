import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.HRayClasses
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.HStoppedPaths
import Mathlib.Topology.Maps.Basic

/-! The endpoint space and its boundary topology in GEO-05, D01.04. -/

namespace Geo05.EndpointSpaceSpec

universe u

noncomputable section

variable {X : Type u} [MetricSpace X] {o : X}

/-- The interior points and ray classes have distinct tags. -/
inductive EndpointSpace (o : X) : Type u
  | ofPoint : X → EndpointSpace o
  | ofBoundary : RayClassSpec.RayBoundary o → EndpointSpace o

abbrev EndpointSpaceValue (o : X) := EndpointSpace o

abbrev ofPoint (x : X) : EndpointSpace o := EndpointSpace.ofPoint x

abbrev ofBoundary (b : RayClassSpec.RayBoundary o) : EndpointSpace o := EndpointSpace.ofBoundary b

/-- Evaluate finite paths at their terminal time and send infinite paths to their ray class. -/
def endpoint (p : StoppedPathSpec.StoppedPath o) : EndpointSpace o :=
  if h : StoppedPathSpec.length p = ⊤ then
    EndpointSpace.ofBoundary (RayClassSpec.rayClass (StoppedPathSpec.toRay ⟨p, h⟩))
  else
    EndpointSpace.ofPoint (StoppedPathSpec.endpoint ⟨p, h⟩)

/-- The endpoint topology is the quotient topology when the endpoint map is onto. -/
abbrev topology (o : X) : TopologicalSpace (EndpointSpace o) :=
  TopologicalSpace.coinduced (endpoint (o := o)) (StoppedPathSpec.stoppedPathTopology o)

/-- Give the ray classes the subspace topology in the endpoint space. -/
abbrev boundaryTopology (o : X) : TopologicalSpace (RayClassSpec.RayBoundary o) :=
  TopologicalSpace.induced EndpointSpace.ofBoundary (topology o)

def EndpointSpaceType := ∀ {X : Type u} [MetricSpace X], X → Type u

def ofPointType :=
  ∀ {X : Type u} [MetricSpace X] {o : X}, X → EndpointSpace o

def ofBoundaryType :=
  ∀ {X : Type u} [MetricSpace X] {o : X}, RayClassSpec.RayBoundary o → EndpointSpace o

def endpointType :=
  ∀ {X : Type u} [MetricSpace X] {o : X}, StoppedPathSpec.StoppedPath o → EndpointSpace o

def topologyType :=
  ∀ {X : Type u} [MetricSpace X] (o : X), TopologicalSpace (EndpointSpace o)

def boundaryTopologyType :=
  ∀ {X : Type u} [MetricSpace X] (o : X), TopologicalSpace (RayClassSpec.RayBoundary o)

def endpoint_finite : Prop :=
  ∀ {X : Type u} [MetricSpace X] {o : X} (p : StoppedPathSpec.Finite o),
    endpoint p.val = EndpointSpace.ofPoint (StoppedPathSpec.endpoint p)

def endpoint_infinite : Prop :=
  ∀ {X : Type u} [MetricSpace X] {o : X} (p : StoppedPathSpec.Infinite o),
    endpoint p.val = EndpointSpace.ofBoundary (RayClassSpec.rayClass (StoppedPathSpec.toRay p))

def endpoint_ofSegment : Prop :=
  ∀ {X : Type u} [MetricSpace X] {o x : X} (s : SegmentSpec.UnitSegment o x),
    endpoint (StoppedPathSpec.ofSegment s).val = EndpointSpace.ofPoint x

def endpoint_ofRay : Prop :=
  ∀ {X : Type u} [MetricSpace X] {o : X} (r : SegmentSpec.GeodesicRay o),
    endpoint (StoppedPathSpec.ofRay r).val = EndpointSpace.ofBoundary (RayClassSpec.rayClass r)

def endpoint_surjective : Prop :=
  ∀ {X : Type u} [MetricSpace X] {o : X}, SegmentSpec.Geodesic X →
    Function.Surjective (endpoint (o := o))

def endpoint_isCoinducing : Prop :=
  ∀ {X : Type u} [MetricSpace X] {o : X},
    @Topology.IsCoinducing _ _ (StoppedPathSpec.stoppedPathTopology o) (topology o)
      (endpoint (o := o))

def endpoint_isQuotientMap : Prop :=
  ∀ {X : Type u} [MetricSpace X] {o : X}, SegmentSpec.Geodesic X →
    @Topology.IsQuotientMap _ _ (StoppedPathSpec.stoppedPathTopology o) (topology o)
      (endpoint (o := o))

def ofBoundary_isEmbedding : Prop :=
  ∀ {X : Type u} [MetricSpace X] {o : X},
    @Topology.IsEmbedding _ _ (boundaryTopology o) (topology o) EndpointSpace.ofBoundary

end

end Geo05.EndpointSpaceSpec
