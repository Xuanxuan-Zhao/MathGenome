import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.RegularExp
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Geometry.PolarVolumeIntegration
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Geometry.CutTime

set_option autoImplicit false

namespace Specs.Geo0701.RegularPolarChart

open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.TangentData
  SmoothManifolds.MaximalFlowData
open P202.MetricData P202.ConnectionData P202.LeviCivitaData P202.GeodesicData
  P202.CompletenessData P202.CompleteExponentialData P202.ExponentialData
  P202.ExponentialJacobiData P202.CutTimeData P202.PolarIntegrationData
open Specs.Geo0701.RegularExp

universe u

/-- When the open radius lies below or at all cut times, the normal chart in
any orthonormal coordinates has source the open length-metric ball. The
distance formula covers the entire open tangent ball, including the origin. -/
def normalChartOfLeCutTime : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] [ConnectedSpace M]
    (S : SmoothManifold n .euclidean M) (g : RiemannianMetric S),
    2 ≤ n → LengthMetricComplete g →
    ∀ (C : Connection (tangentBundle S)), IsLeviCivita g C →
    ∀ (F : CurveFamily (Phase S)), IsMaximalFamily S C F →
    ∀ (p : M) (r : ℝ), 0 < r →
    (∀ v : UnitDirection g p, ENNReal.ofReal r ≤ cutTime g F p v) →
    (∀ w ∈ fiberBall g p r,
      lengthDistance g p (fiberExponential F p w) = tangentNorm g p w) ∧
    ∀ (E : TangentSpace S p ≃ₗ[ℝ] Euclidean n), IsOrthonormalCoordinates g p E →
      ∃ c : ModelChart n .euclidean M,
        IsNormalChart g F p E r c ∧ c.source = metricBall g p r

/-- Injectivity and nonsingularity on the open tangent ball exclude a cut
time strictly inside the radius. Completeness gives the time-one domain. -/
def leCutTimeOfRegular : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] [ConnectedSpace M]
    (S : SmoothManifold n .euclidean M) (g : RiemannianMetric S),
    2 ≤ n → LengthMetricComplete g →
    ∀ (C : Connection (tangentBundle S)), IsLeviCivita g C →
    ∀ (F : CurveFamily (Phase S)), IsMaximalFamily S C F →
    ∀ (p : M) (r : ℝ), 0 < r →
    Set.InjOn (fiberExponential F p) (fiberBall g p r) →
    (∀ w ∈ fiberBall g p r, Function.Bijective (fiberDifferential S F p w)) →
    ∀ v : UnitDirection g p, ENNReal.ofReal r ≤ cutTime g F p v

end Specs.Geo0701.RegularPolarChart
