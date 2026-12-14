import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.C0411
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Geometry.KillingHopf

set_option autoImplicit false

namespace Specs.Geo0701.DeckGeometry

open SmoothManifolds.AtlasData SmoothManifolds.CoveringData SmoothManifolds.MapData
  SmoothManifolds.MaximalFlowData SmoothManifolds.TangentData
open P202.MetricData P202.ConnectionData P202.LeviCivitaData P202.CurvatureData
  P202.GeodesicData P202.CompletenessData P202.HopfRinowData P202.CoveringMetricData
  P202.KillingHopfData
open P202Specs.Topology

universe u

/-- Every simply connected covering of the compact negatively curved base
carries the complete pullback geometry. The connection, curvature and maximal
geodesic family all belong to this same lifted Riemannian manifold. -/
def liftedGeometryType : Prop :=
  ∀ {n : ℕ} {M E : Type u} [TopologicalSpace M] [ConnectedSpace M] [CompactSpace M]
    [TopologicalSpace E] [SimplyConnectedSpace E],
    2 ≤ n → ∀ (S : SmoothManifold n .euclidean M) (g : RiemannianMetric S)
      (C : Connection (tangentBundle S)), IsLeviCivita g C →
    ∀ R : CurvatureTensor S, RepresentsCurvature C R →
    (∀ (p : M) (v w : TangentSpace S p) (hv : LinearIndependent ℝ ![v, w]),
      sectionalCurvature g R p v w hv < 0) →
    ∀ (π : E → M), Covering π →
    ∃ T : SmoothManifold n .euclidean E,
      T.smoothStructure.val = maximalExtension ⊤ (liftedAtlas S.smoothStructure.val π) ∧
      Nonempty (Diffeomorph T.smoothStructure.val {P202.CartanHadamardData.euclideanChart n}) ∧
      ∃ hp : SmoothCovering T S π,
      ∃ h : RiemannianMetric T,
        IsLocalIsometry h g π ∧
        (∀ x v w, pairing h x v w = pairing g (π x)
          (SmoothManifolds.differential T S π hp.2.1 x v)
          (SmoothManifolds.differential T S π hp.2.1 x w)) ∧
        LengthMetricComplete h ∧
        (∀ A : DeckGroup π, IsRiemannianIsometry h h A.val) ∧
        ∃ D : Connection (tangentBundle T),
          IsLeviCivita h D ∧ GeodesicallyComplete T D ∧
          ∃ Q : CurvatureTensor T,
            RepresentsCurvature D Q ∧
            (∀ (x : E) (v w : TangentSpace T x) (hv : LinearIndependent ℝ ![v, w]),
              sectionalCurvature h Q x v w hv < 0) ∧
            ∃ F : CurveFamily (Phase T), IsMaximalFamily T D F

end Specs.Geo0701.DeckGeometry
