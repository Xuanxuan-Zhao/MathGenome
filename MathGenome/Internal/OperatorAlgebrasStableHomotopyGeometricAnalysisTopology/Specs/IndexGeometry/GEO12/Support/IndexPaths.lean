import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.Geodesics
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.ReducedLength
noncomputable section
open scoped Manifold ContDiff Topology
open MeasureTheory Set Filter
open IndexGeometry.GEO12 IndexGeometry.GEO12.Geometry IndexGeometry.GEO12.ReducedLength
open SmoothManifolds.AtlasData SmoothManifolds.MapData SmoothManifolds.BundleOperationsData
open SmoothManifolds.TangentData (TangentSpace)
open P202.ConnectionData P202.LeviCivitaData
open P202.SecondVariationData P202.MinimizingIndexData
open P202.CurveData (PiecewiseC1Curve)
open IndexGeometry.GEO12.Atlas
set_option maxHeartbeats 1200000

def Specs.IndexGeometry.GEO12.IndexPaths.paths : Prop :=
  ∀ (N : Manifold) (k : RiemannianMetric N), Closed N →
      ∀ (S : SmoothManifold N.dim .euclidean N) (m : P202.MetricData.RiemannianMetric S)
      (C : Connection (tangentBundle S))
      (e : ∀ p, TangentSpace S p ≃ₗ[ℝ] TangentSpace N.presentation p),
      IsSmoothMap N.presentation S id → IsSmoothMap S N.presentation id →
      (∀ p, SmoothManifolds.DifferentialData.IsDifferential S N.presentation id p
        (e p).toLinearMap) →
      (∀ p v w, P202.MetricData.pairing m p v w =
        k.g p ((tangentEquiv N p).symm (e p v)) ((tangentEquiv N p).symm (e p w))) →
      IsLeviCivita m C →
      ∀ c : PiecewiseC1Curve S 0 1, IsAffineGeodesicSegment C c 0 1 →
      IsLengthMinimizing m c →
      ContMDiffOn 𝓘(ℝ, ℝ) N.model ∞ c Geometry.unitInterval ∧
      (∀ r ∈ Geometry.unitInterval, speedSq k c Geometry.unitInterval r =
        (distance k (c 0) (c 1)).toReal^2) ∧
      ∀ r ∈ Geometry.unitInterval, (tangentEquiv N (c r)).symm
        (e (c r) (segmentTangent S c 0 1 r)) = velocity c Geometry.unitInterval r
