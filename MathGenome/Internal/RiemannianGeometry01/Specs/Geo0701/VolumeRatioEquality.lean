import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Geometry.BishopGromov

set_option autoImplicit false

namespace Geo0701Specs.VolumeRatioEquality

open SmoothManifolds.ModelData SmoothManifolds.AtlasData
  P202.MetricData P202.ConnectionData P202.LeviCivitaData P202.CurvatureData
  P202.CompletenessData P202.PolarComparisonData P202.PolarIntegrationData
  P202.BishopGromovData

universe u

/-- C05.03: equality of the ratios at two distinct positive comparison radii
forces equality of the actual ball volumes at the larger radius. -/
def volumeRatioEqualityType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] [ConnectedSpace M]
    (S : SmoothManifold n .euclidean M) (g : RiemannianMetric S), 2 ≤ n →
    LengthMetricComplete g →
    ∀ C : Connection (tangentBundle S), IsLeviCivita g C →
    ∀ R : CurvatureTensor S, RepresentsCurvature C R →
    ∀ k : ℝ, RicciLowerBound g R k →
    ∀ V : ℝ → ENNReal, IsModelVolume n k V →
    ∀ (p : M) (r₀ r : ℝ), 0 < r₀ → r₀ < r → r ∈ comparisonInterval k →
      volumeRatio g p V r₀ = volumeRatio g p V r →
      ballVolume g p r = V r

end Geo0701Specs.VolumeRatioEquality
