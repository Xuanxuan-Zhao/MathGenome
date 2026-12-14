import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.InjectivityRadius
import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.ModelFunctions

set_option autoImplicit false

open SmoothManifolds.AtlasData SmoothManifolds.TangentData SmoothManifolds.MaximalFlowData
open P202.MetricData P202.ConnectionData P202.LeviCivitaData P202.GeodesicData
  P202.CurvatureData P202.PolarIntegrationData
open Specs.Geo0701.ModelFunctions

namespace Geo0701Specs.C0502

universe u

/-- Günther's lower volume comparison for the open length-distance ball. -/
def volume_lower_boundType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] [ConnectedSpace M]
    {S : SmoothManifold n .euclidean M} (g : RiemannianMetric S), 2 ≤ n →
    ∀ (C : Connection (tangentBundle S)), IsLeviCivita g C →
    ∀ (T : CurvatureTensor S), RepresentsCurvature C T →
    ∀ (F : CurveFamily (Phase S)), IsMaximalFamily S C F →
    ∀ k : ℝ,
      (∀ (q : M) (X Y : TangentSpace S q) (hXY : LinearIndependent ℝ ![X, Y]),
        sectionalCurvature g T q X Y hXY ≤ k) →
    ∀ (p : M) (R : ℝ), 0 < R →
      ENNReal.ofReal R ≤ bValue k →
      ENNReal.ofReal R ≤ Geo0701Specs.InjectivityRadius.injAtValue g F p →
      omega n * ENNReal.ofReal (∫ t in (0 : ℝ)..R, sValue k t ^ (n - 1)) ≤
        ballVolume g p R

end Geo0701Specs.C0502
