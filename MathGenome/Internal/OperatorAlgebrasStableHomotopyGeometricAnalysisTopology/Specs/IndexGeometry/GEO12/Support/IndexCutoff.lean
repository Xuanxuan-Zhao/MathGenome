import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.Geodesics
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Geometry.RicciScalarBianchi

open SmoothManifolds.AtlasData P202.ConnectionData P202.LeviCivitaData
open P202.CurvatureData P202.SecondVariationData P202.MinimizingIndexData P202.CurveData
open Set MeasureTheory

namespace Specs.IndexGeometry.GEO12.IndexCutoff

def weighted : Prop :=
  ∀ {n : ℕ} {X : Type} [TopologicalSpace X]
    (S : SmoothManifold n .euclidean X) (m : P202.MetricData.RiemannianMetric S)
    (C : Connection (tangentBundle S)) (T : CurvatureTensor S),
    IsLeviCivita m C → RepresentsCurvature C T →
    ∀ c : PiecewiseC1Curve S 0 1, IsAffineGeodesicSegment C c 0 1 →
    IsLengthMinimizing m c → ∀ b : ℝ, 0 < b → 2*b < 1 →
    (∫ t in Icc (0:ℝ) 1, (min 1 (min (t/b) ((1-t)/b)))^2 *
      P202.RicciData.ricci T (c t) (segmentTangent S c 0 1 t)
        (segmentTangent S c 0 1 t)) ≤ 2*n/b

end Specs.IndexGeometry.GEO12.IndexCutoff
