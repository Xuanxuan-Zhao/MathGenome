import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.C0210Fixed
import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.GeodesicSegments

set_option autoImplicit false

namespace Specs.Geo0701.ShortenedRegular

open Set
open scoped ENNReal
open SmoothManifolds.AtlasData SmoothManifolds.TangentData SmoothManifolds.MaximalFlowData
open P202.MetricData P202.CurveData P202.ConnectionData P202.LeviCivitaData
  P202.GeodesicData P202.CurvatureData P202.ExponentialData P202.CompletenessData
  P202.CompleteExponentialData P202.CutTimeData P202.MinimizingIndexData
  P202.SecondVariationData

universe u

/-- Every positive shortening at the initial end of a unit minimizing
segment puts the endpoint strictly inside the new radial minimizing interval. -/
def shortened_regularType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] [ConnectedSpace M]
    (S : SmoothManifold n .euclidean M) (g : RiemannianMetric S),
    LengthMetricComplete g →
    ∀ (C : Connection (tangentBundle S)), IsLeviCivita g C →
    ∀ (R : CurvatureTensor S), RepresentsCurvature C R →
    ∀ (F : CurveFamily (Phase S)), IsMaximalFamily S C F →
    ∀ {ε t : ℝ}, 0 < ε → ε < t → ∀ (γ : PiecewiseC1Curve S 0 t),
      IsAffineGeodesicSegment C γ 0 t → IsLengthMinimizing g γ →
      (∀ s ∈ Icc (0 : ℝ) t, tangentNorm g (γ s) (segmentTangent S γ 0 t s) = 1) →
      ∃ v : UnitDirection g (γ ε),
        v.val = segmentTangent S γ 0 t ε ∧
        fiberExponential F (γ ε) ((t - ε) • v.val) = γ t ∧
        lengthDistance g (γ ε) (γ t) = t - ε ∧
        ENNReal.ofReal (t - ε) < cutTime g F (γ ε) v

end Specs.Geo0701.ShortenedRegular
