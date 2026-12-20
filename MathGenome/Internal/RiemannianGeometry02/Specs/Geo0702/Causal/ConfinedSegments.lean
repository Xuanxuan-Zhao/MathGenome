import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Causal.Conventions
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Geometry.GeodesicIVP

set_option autoImplicit false

namespace Specs.Geo0702.Causal.ConfinedSegments

open SmoothManifolds.AtlasData SmoothManifolds.TangentData
  SmoothManifolds.MaximalFlowData
open P202.ConnectionData P202.MetricData P202.GeodesicData
open Set

universe u

/-- Every geodesic segment confined to a sufficiently small neighborhood has
small initial speed in the auxiliary Riemannian metric. A segment is the
restriction to the closed unit interval of an affine geodesic on an open
interval containing it. -/
def InitialSpeedBound : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n .euclidean M}
    (g : Specs.Geo0702.Causal.Conventions.PseudoRiemannianMetric S)
    (C : Connection (tangentBundle S)),
    Geo0701.PseudoMetricData.Specs.IsLeviCivita g.toPseudoMetric C →
    ∀ (F : CurveFamily (Phase S)), IsMaximalFamily S C F →
    ∀ (h : RiemannianMetric S) (x : M) (ε : ℝ), 0 < ε →
      ∃ U : Set M, IsOpen U ∧ x ∈ U ∧
        ∀ (I : D13Unified.OpenTimeInterval) (q : ℝ → Phase S),
          Icc (0 : ℝ) 1 ⊆ I.carrier → IsGeodesicOn S C I.carrier q →
          MapsTo (fun t => (q t).1) (Icc (0 : ℝ) 1) U →
          tangentNorm h (q 0).1 (q 0).2 < ε

end Specs.Geo0702.Causal.ConfinedSegments
