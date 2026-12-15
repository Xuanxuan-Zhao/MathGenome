import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.HCompactEndpoint
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.HMixedProducts

/-! The sequential Gromov-product criterion for convergence to the ray boundary. -/

namespace Geo05.ConvergenceSpec

open Filter
open scoped Topology

universe u

/-- The criterion holds for independent choices of all the rays representing
the sequence terms and for any ray representing the proposed limit. -/
def tendsto_boundary_iff_product : Prop :=
  ∀ {X : Type u} [MetricSpace X] [ProperSpace X] {o : X} {τ : ℝ},
    SegmentSpec.Geodesic X → HTripodSpec.UniformTripodFiberBound X τ →
    letI : TopologicalSpace (EndpointSpaceSpec.EndpointSpace o) := EndpointSpaceSpec.topology o
    ∀ (a : ℕ → HMixedProductsSpec.PointOrRay o) (r : SegmentSpec.GeodesicRay o),
      Tendsto
        (fun n => (a n).elim EndpointSpaceSpec.EndpointSpace.ofPoint
          (fun s => EndpointSpaceSpec.EndpointSpace.ofBoundary (RayClassSpec.rayClass s)))
        atTop (𝓝 (EndpointSpaceSpec.EndpointSpace.ofBoundary (RayClassSpec.rayClass r))) ↔
      Tendsto (fun n => HMixedProductsSpec.extendedGromovProduct o (a n) (.inr r))
        atTop (𝓝 ⊤)

end Geo05.ConvergenceSpec
