import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Geometry.CurvatureAlgebra
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Topology.FundamentalGroupoid

set_option autoImplicit false

namespace Specs.Geo0701.D0311

open SmoothManifolds.AtlasData SmoothManifolds.TangentData
open P202.MetricData P202.ConnectionData P202.LeviCivitaData P202.CurvatureData
open P202Specs.Topology

universe u

/-- Preissmann's theorem for the based fundamental group of a compact,
connected, boundaryless Riemannian manifold of strictly negative sectional curvature. -/
def preissmannType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] [ConnectedSpace M] [CompactSpace M],
    2 ≤ n → ∀ (S : SmoothManifold n .euclidean M) (g : RiemannianMetric S)
      (C : Connection (tangentBundle S)), IsLeviCivita g C →
    ∀ R : CurvatureTensor S, RepresentsCurvature C R →
    (∀ (p : M) (v w : TangentSpace S p) (hv : LinearIndependent ℝ ![v, w]),
      sectionalCurvature g R p v w hv < 0) →
    ∀ (b : M) (H : Subgroup (Pi1 M b)), Nontrivial H →
      (∀ a d : H, a * d = d * a) → Nonempty (H ≃* Multiplicative ℤ)

end Specs.Geo0701.D0311
