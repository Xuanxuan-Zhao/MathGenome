import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.HRayClasses
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.HStoppedPaths
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.HEndpointSpace

/-! The pointed endpoint space of segments and rays. -/

namespace Geo05

universe u

noncomputable section

variable {X : Type u} [MetricSpace X] {o x : X}

abbrev EndpointSpace (o : X) := EndpointSpaceSpec.EndpointSpace o

namespace EndpointSpace

abbrev ofPoint (x : X) : EndpointSpace o := EndpointSpaceSpec.EndpointSpace.ofPoint x

abbrev ofBoundary (b : RayBoundary o) : EndpointSpace o :=
  EndpointSpaceSpec.EndpointSpace.ofBoundary b

/-- Send a stopped segment to its terminal point and a ray to its asymptotic class. -/
def endpoint (p : StoppedPath o) : EndpointSpace o :=
  if h : p.length = ⊤ then
    ofBoundary (RayBoundary.ofRay (StoppedPath.toRay ⟨p, h⟩))
  else
    ofPoint (StoppedPath.endpoint ⟨p, h⟩)

/-- The topology induced on the target by the endpoint map. -/
instance topology (o : X) : TopologicalSpace (EndpointSpace o) :=
  TopologicalSpace.coinduced endpoint (StoppedPath.topology o)

/-- Ray classes carry the subspace topology from the endpoint space. -/
instance _root_.Geo05.RayBoundary.topology (o : X) : TopologicalSpace (RayBoundary o) :=
  TopologicalSpace.induced ofBoundary (EndpointSpace.topology o)

@[simp]
theorem endpoint_finite (p : StoppedPath.Finite o) :
    endpoint p.val = ofPoint (StoppedPath.endpoint p) := by
  rw [endpoint, dite_eq_right p.property]

@[simp]
theorem endpoint_infinite (p : StoppedPath.Infinite o) :
    endpoint p.val = ofBoundary (RayBoundary.ofRay (StoppedPath.toRay p)) := by
  rw [endpoint, dite_eq_left p.property]

@[simp]
theorem endpoint_ofSegment (s : UnitSegment o x) :
    endpoint (StoppedPath.ofSegment s).val = ofPoint x := by
  rw [endpoint_finite, StoppedPath.endpoint_ofSegment]

@[simp]
theorem endpoint_ofRay (r : GeodesicRay o) :
    endpoint (StoppedPath.ofRay r).val = ofBoundary (RayBoundary.ofRay r) := by
  rw [endpoint_infinite]
  rfl

theorem endpoint_surjective (hX : Geodesic X) :
    Function.Surjective (endpoint (o := o)) := by
  intro y
  cases y with
  | ofPoint x =>
      obtain ⟨s⟩ := hX o x
      exact ⟨(StoppedPath.ofSegment s).val, endpoint_ofSegment s⟩
  | ofBoundary b =>
      refine Quotient.inductionOn (s := raySetoid o) b ?_
      intro r
      exact ⟨(StoppedPath.ofRay r).val, endpoint_ofRay r⟩

theorem endpoint_isCoinducing : Topology.IsCoinducing (endpoint (o := o)) :=
  ⟨rfl⟩

theorem endpoint_isQuotientMap (hX : Geodesic X) :
    Topology.IsQuotientMap (endpoint (o := o)) :=
  ⟨endpoint_isCoinducing, endpoint_surjective hX⟩

theorem ofBoundary_isEmbedding : Topology.IsEmbedding (ofBoundary (o := o)) :=
  ⟨⟨rfl⟩, fun _ _ h => EndpointSpaceSpec.EndpointSpace.ofBoundary.inj h⟩

end EndpointSpace

end

end Geo05
