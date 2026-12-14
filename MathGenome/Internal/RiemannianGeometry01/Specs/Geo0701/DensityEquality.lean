import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.ModelFunctions

set_option autoImplicit false

open scoped ENNReal

namespace Specs.Geo0701.DensityEquality

open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.MaximalFlowData
  P202.MetricData P202.ConnectionData P202.LeviCivitaData P202.GeodesicData
  P202.CompletenessData P202.CurvatureData P202.PolarComparisonData
  P202.PolarVolumeData P202.PolarIntegrationData
open Set MeasureTheory

universe u

/-- Equality of the ball volume with the model integral forces equality of the
truncated and model polar densities for radial Lebesgue times angular measure. -/
def ae_truncatedDensity_eqType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] [ConnectedSpace M]
    (S : SmoothManifold n .euclidean M) (g : RiemannianMetric S), 2 ≤ n →
    LengthMetricComplete g → ∀ C : Connection (tangentBundle S), IsLeviCivita g C →
    ∀ R : CurvatureTensor S, RepresentsCurvature C R →
    ∀ k : ℝ, RicciLowerBound g R k →
    ∀ F : CurveFamily (Phase S), IsMaximalFamily S C F →
    ∀ (p : M) (r : ℝ), 0 < r → ENNReal.ofReal r < ModelFunctions.bValue k →
    ballVolume g p r =
      omega n * ENNReal.ofReal (∫ t in (0 : ℝ)..r, ModelFunctions.sValue k t ^ (n - 1)) →
    ∀ᵐ tv ∂((volume.restrict (Ioo (0 : ℝ) r)).prod (sphereMeasure g p)),
      truncatedDensity g F p tv = ModelFunctions.sValue k tv.1 ^ (n - 1)

end Specs.Geo0701.DensityEquality
