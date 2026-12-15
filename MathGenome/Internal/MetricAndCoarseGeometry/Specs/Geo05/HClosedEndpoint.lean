import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.HEndpointSpace
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.HTripod

/-! The closed relation identifying representatives of endpoints in D01.04. -/

namespace Geo05.ClosedEndpointSpec

open StoppedPathSpec (StoppedPath Time length curve)

universe u

def endpoint_eq_iff : Prop :=
  ∀ {X : Type u} [MetricSpace X] {o : X} {τ : ℝ},
    SegmentSpec.Geodesic X → HTripodSpec.UniformTripodFiberBound X τ →
    ∀ p q : StoppedPath o,
      EndpointSpaceSpec.endpoint p = EndpointSpaceSpec.endpoint q ↔
        length p = length q ∧
        (∀ t : Time, dist (curve p t) (curve q t) ≤ τ) ∧
        (∀ t : Time, ENNReal.ofReal t.val ≤ length p ∨ curve p t = curve q t)

def isClosed_endpointRelation : Prop :=
  ∀ {X : Type u} [MetricSpace X] {o : X} {τ : ℝ},
    SegmentSpec.Geodesic X → HTripodSpec.UniformTripodFiberBound X τ →
    @IsClosed (StoppedPath o × StoppedPath o)
      (@instTopologicalSpaceProd _ _ (StoppedPathSpec.stoppedPathTopology o)
        (StoppedPathSpec.stoppedPathTopology o))
      {pq | EndpointSpaceSpec.endpoint pq.1 = EndpointSpaceSpec.endpoint pq.2}

end Geo05.ClosedEndpointSpec
