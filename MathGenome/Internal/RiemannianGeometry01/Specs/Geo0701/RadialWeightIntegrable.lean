import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.ModelFunctions
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Geometry.CutLocusNull
import Mathlib.MeasureTheory.Function.LocallyIntegrable

set_option autoImplicit false

namespace Specs.Geo0701.RadialWeightIntegrable

open MeasureTheory
open SmoothManifolds.AtlasData SmoothManifolds.TangentData SmoothManifolds.MaximalFlowData
open P202.MetricData P202.ConnectionData P202.LeviCivitaData P202.GeodesicData
open P202.CurvatureData P202.CompletenessData P202.CompleteExponentialData
open P202.PolarComparisonData P202.PolarIntegrationData

universe u

/-- The model cotangent of the distance is absolutely integrable on every
finite ball strictly within the comparison radius. The real quotient takes
value zero at the pole. -/
def integrableOn_ballType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] [ConnectedSpace M]
    (S : SmoothManifold n .euclidean M) (g : RiemannianMetric S), 2 ≤ n →
    LengthMetricComplete g → ∀ C : Connection (tangentBundle S), IsLeviCivita g C →
    ∀ R : CurvatureTensor S, RepresentsCurvature C R →
    ∀ k : ℝ, RicciLowerBound g R k →
    ∀ (F : CurveFamily (Phase S)), IsMaximalFamily S C F → ∀ (p : M) (L : ℝ),
    0 < L → ENNReal.ofReal L < ModelFunctions.bValue k →
    letI : MeasurableSpace M := borel M
    IntegrableOn (fun x => ModelFunctions.comparisonCotangentValue k (lengthDistance g p x))
      (metricBall g p L) (P202.CutNullData.volume g)

/-- Local integrability includes the pole and holds on the whole manifold
when the comparison radius is infinite. -/
def locallyIntegrableOn_comparisonBallType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] [ConnectedSpace M]
    (S : SmoothManifold n .euclidean M) (g : RiemannianMetric S), 2 ≤ n →
    LengthMetricComplete g → ∀ C : Connection (tangentBundle S), IsLeviCivita g C →
    ∀ R : CurvatureTensor S, RepresentsCurvature C R →
    ∀ k : ℝ, RicciLowerBound g R k →
    ∀ (F : CurveFamily (Phase S)), IsMaximalFamily S C F → ∀ p : M,
    letI : MeasurableSpace M := borel M
    LocallyIntegrableOn
      (fun x => ModelFunctions.comparisonCotangentValue k (lengthDistance g p x))
      {x | ENNReal.ofReal (lengthDistance g p x) < ModelFunctions.bValue k}
      (P202.CutNullData.volume g)

end Specs.Geo0701.RadialWeightIntegrable
