import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Geometry.MinimizingIndexForm
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Geometry.LeviCivita

open SmoothManifolds.AtlasData SmoothManifolds.MaximalFlowData
open P202.GeodesicData P202.CurveData P202.ConnectionData P202.LeviCivitaData
open P202.SecondVariationData P202.MinimizingIndexData

def Specs.IndexGeometry.GEO12.IndexMinimizer.segment : Prop :=
  ∀ {n : ℕ} {X : Type} [TopologicalSpace X] [CompactSpace X]
      (S : SmoothManifold n .euclidean X) (m : P202.MetricData.RiemannianMetric S)
      (C : Connection (tangentBundle S)) (F : CurveFamily (Phase S)),
      IsLeviCivita m C → P202.GeodesicData.IsMaximalFamily S C F →
      ∀ p x : X, x ∈ connectedComponent p → p ≠ x →
      ∃ c : PiecewiseC1Curve S 0 1, c 0 = p ∧ c 1 = x ∧
        IsAffineGeodesicSegment C c 0 1 ∧ IsLengthMinimizing m c
