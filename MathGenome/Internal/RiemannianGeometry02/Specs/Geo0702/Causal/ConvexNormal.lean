import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Causal.NormalData

set_option autoImplicit false

namespace Specs.Geo0702.Causal.ConvexNormal

open SmoothManifolds.AtlasData SmoothManifolds.MaximalFlowData
open P202.ConnectionData P202.GeodesicData P202.MetricData
open Specs.Geo0702.Causal.Conventions Specs.Geo0702.Causal.NormalData

universe u

/-- The geometric part of D02.04, with an arbitrary prescribed open
neighborhood so that it applies inside a time chart and its shrinkings. -/
def ExistsConvexNormalNeighborhood : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n .euclidean M} (g : PseudoRiemannianMetric S)
    (C : Connection (tangentBundle S)),
    _root_.Geo0701.PseudoMetricData.Specs.IsLeviCivita g.toPseudoMetric C →
    ∀ (F : CurveFamily (Phase S)), IsMaximalFamily S C F →
    ∀ (_h : RiemannianMetric S) (x : M) (O : Set M), IsOpen O → x ∈ O →
      ∃ U : Set M, x ∈ U ∧ U ⊆ O ∧ Nonempty (ConvexNormalNeighborhood C F U)

end Specs.Geo0702.Causal.ConvexNormal
