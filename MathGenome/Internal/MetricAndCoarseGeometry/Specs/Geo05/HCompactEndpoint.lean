import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.HClosedEndpoint
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.HCompactPaths

/-! Compactness and sequential convergence for the endpoint quotient in D01.04. -/

namespace Geo05.CompactEndpointSpec

open Filter TopologicalSpace
open scoped Topology

universe u

/-- The endpoint quotient of a proper geodesic space with bounded tripod fibers
is compact, Hausdorff, and metrizable in its given quotient topology. -/
def compactHausdorffMetrizable : Prop :=
  ∀ {X : Type u} [MetricSpace X] [ProperSpace X] (o : X) {τ : ℝ},
    SegmentSpec.Geodesic X → HTripodSpec.UniformTripodFiberBound X τ →
    letI : TopologicalSpace (EndpointSpaceSpec.EndpointSpace o) := EndpointSpaceSpec.topology o
    CompactSpace (EndpointSpaceSpec.EndpointSpace o) ∧
      T2Space (EndpointSpaceSpec.EndpointSpace o) ∧
      MetrizableSpace (EndpointSpaceSpec.EndpointSpace o)

/-- For any choice of representatives, convergence in the endpoint quotient
is characterized by the endpoints of all convergent subsequences of those representatives. -/
def tendsto_iff_subsequence_endpoints : Prop :=
  ∀ {X : Type u} [MetricSpace X] [ProperSpace X] {o : X} {τ : ℝ},
    SegmentSpec.Geodesic X → HTripodSpec.UniformTripodFiberBound X τ →
    letI : TopologicalSpace (EndpointSpaceSpec.EndpointSpace o) := EndpointSpaceSpec.topology o
    ∀ (x : ℕ → EndpointSpaceSpec.EndpointSpace o) (c : EndpointSpaceSpec.EndpointSpace o)
      (p : ℕ → StoppedPathSpec.StoppedPath o),
      (∀ n, EndpointSpaceSpec.endpoint (p n) = x n) →
      (Tendsto x atTop (𝓝 c) ↔
        ∀ (φ : ℕ → ℕ) (q : StoppedPathSpec.StoppedPath o), StrictMono φ →
          Tendsto (p ∘ φ) atTop (𝓝 q) → EndpointSpaceSpec.endpoint q = c)

end Geo05.CompactEndpointSpec
