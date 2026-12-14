import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Geometry.MyersDiameterCompact
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Geometry.KillingHopf

set_option autoImplicit false

namespace Specs.Geo0701.D0312

open SmoothManifolds.AtlasData
open P202.MetricData P202.ConnectionData P202.LeviCivitaData P202.CurvatureData
  P202.CompletenessData P202.MyersData P202.SpaceFormData P202.KillingHopfData

universe u

/-- Cheng's maximal diameter rigidity for the intrinsic length metric.
The sphere has its induced round metric and the isometry is smooth in both directions. -/
def cheng_maximal_diameterType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] [ConnectedSpace M]
    (S : SmoothManifold n .euclidean M) (g : RiemannianMetric S)
    (C : Connection (tangentBundle S)), IsLeviCivita g C →
    ∀ R : CurvatureTensor S, RepresentsCurvature C R → 2 ≤ n →
    ∀ k : ℝ, 0 < k → RicciLowerBound g R k → LengthMetricComplete g →
      lengthDiameter g ≤ Real.pi / Real.sqrt k ∧
      (lengthDiameter g = Real.pi / Real.sqrt k ↔
        ∃ (A : EuclideanModel (n + 1)) (B : SphericalModel n (1 / Real.sqrt k) A),
          Nonempty (CrossIsometry S B.manifold g B.metric))

end Specs.Geo0701.D0312
