import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.UniversalDeck
import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.DeckGeometry
import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.GeodesicLines

set_option autoImplicit false

namespace Specs.Geo0701.AxisExistence

open SmoothManifolds.AtlasData SmoothManifolds.CoveringData SmoothManifolds.MapData
  SmoothManifolds.MaximalFlowData SmoothManifolds.TangentData
open P202.MetricData P202.ConnectionData P202.LeviCivitaData P202.CurvatureData
  P202.GeodesicData P202.CompletenessData P202.HopfRinowData P202.CoveringMetricData
  P202Specs.Topology
open Geo0701.Specs.UniversalDeck (Total projection)
open Specs.Geo0701.GeodesicLines (isPositiveAxisValue)

universe u

/-- The universal cover with its complete pullback geometry carries a positive
unit-speed axis for each nonidentity deck transformation. -/
def exists_positive_axisType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] [ConnectedSpace M] [CompactSpace M],
    2 ≤ n → ∀ (S : SmoothManifold n .euclidean M) (g : RiemannianMetric S)
      (C : Connection (tangentBundle S)), IsLeviCivita g C →
    ∀ R : CurvatureTensor S, RepresentsCurvature C R →
    (∀ (p : M) (v w : TangentSpace S p) (hv : LinearIndependent ℝ ![v, w]),
      sectionalCurvature g R p v w hv < 0) →
    ∀ b : M,
    ∃ (_hcover : Covering (projection b)) (_hsc : SimplyConnectedSpace (Total b))
      (T : SmoothManifold n .euclidean (Total b)),
      T.smoothStructure.val = maximalExtension ⊤ (liftedAtlas S.smoothStructure.val (projection b)) ∧
      ∃ hp : SmoothCovering T S (projection b),
      ∃ h : RiemannianMetric T,
        IsLocalIsometry h g (projection b) ∧
        (∀ x v w, pairing h x v w = pairing g (projection b x)
          (SmoothManifolds.differential T S (projection b) hp.2.1 x v)
          (SmoothManifolds.differential T S (projection b) hp.2.1 x w)) ∧
        LengthMetricComplete h ∧
        ∃ (D : Connection (tangentBundle T)) (hD : IsLeviCivita h D),
          GeodesicallyComplete T D ∧
          ∃ Q : CurvatureTensor T,
            RepresentsCurvature D Q ∧
            (∀ (x : Total b) (v w : TangentSpace T x) (hv : LinearIndependent ℝ ![v, w]),
              sectionalCurvature h Q x v w hv < 0) ∧
            ∃ F : CurveFamily (Phase T), IsMaximalFamily T D F ∧
            ∀ A : DeckGroup (projection b), A ≠ 1 →
              ∃ q : ℝ → Phase T, isPositiveAxisValue h D hD A.val q

end Specs.Geo0701.AxisExistence
