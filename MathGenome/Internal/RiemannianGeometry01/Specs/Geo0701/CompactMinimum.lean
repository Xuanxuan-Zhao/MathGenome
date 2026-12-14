import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.PointwiseInjectivity
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Geometry.MyersDiameterCompact

set_option autoImplicit false

namespace Geo0701Specs.CompactMinimum

open Set
open scoped ENNReal
open SmoothManifolds.AtlasData SmoothManifolds.TangentData SmoothManifolds.MaximalFlowData
open P202.MetricData P202.ConnectionData P202.LeviCivitaData P202.GeodesicData
  P202.CompletenessData P202.CompleteExponentialData P202.CutTimeData P202.MyersData
open Geo0701Specs.InjectivityRadius

universe u

/-- The intrinsic length metric is complete on a compact connected manifold. -/
def lengthCompleteType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] [ConnectedSpace M] [CompactSpace M]
    (S : SmoothManifold n .euclidean M) (g : RiemannianMetric S),
    LengthMetricComplete g

/-- The set of intrinsic distances is bounded above by its real supremum. -/
def diameterBoundType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] [ConnectedSpace M] [CompactSpace M]
    (S : SmoothManifold n .euclidean M) (g : RiemannianMetric S),
    BddAbove (range (fun z : M × M => lengthDistance g z.1 z.2)) ∧
    ∀ p q : M, lengthDistance g p q ≤ lengthDiameter g

/-- Each unit direction has finite cut time, bounded by the intrinsic diameter. -/
def cutTimeBoundType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] [ConnectedSpace M] [CompactSpace M]
    (S : SmoothManifold n .euclidean M) (g : RiemannianMetric S), 0 < n →
    ∀ (C : Connection (tangentBundle S)), IsLeviCivita g C →
    ∀ (F : CurveFamily (Phase S)), IsMaximalFamily S C F →
    ∀ (p : M) (v : UnitDirection g p),
      cutTime g F p v ≠ ⊤ ∧ cutTime g F p v ≤ ENNReal.ofReal (lengthDiameter g)

/-- A base point and a unit direction realize the positive, finite global
injectivity radius. Every center has an open exponential ball of that radius. -/
def minimumType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] [ConnectedSpace M] [CompactSpace M]
    (S : SmoothManifold n .euclidean M) (g : RiemannianMetric S), 0 < n →
    ∀ (C : Connection (tangentBundle S)), IsLeviCivita g C →
    ∀ (F : CurveFamily (Phase S)), IsMaximalFamily S C F →
      0 < injValue g F ∧ injValue g F < ⊤ ∧
      (∃ (p : M) (v : UnitDirection g p),
        cutTime g F p v = injAtValue g F p ∧ injAtValue g F p = injValue g F) ∧
      ∀ x : M, DiffeoBallValue g F x (injValue g F).toReal

end Geo0701Specs.CompactMinimum
