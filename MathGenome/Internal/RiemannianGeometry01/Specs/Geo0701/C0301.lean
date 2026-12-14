import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Geometry.HopfRinow
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Geometry.CutCriterion

set_option autoImplicit false

namespace Geo0701Specs.C0301

open SmoothManifolds.AtlasData SmoothManifolds.MaximalFlowData
  P202.MetricData P202.ConnectionData P202.LeviCivitaData P202.GeodesicData
  P202.CompletenessData P202.CompleteExponentialData P202.HopfRinowData
  P202.CutCriterionData

universe u

/-- Hopf–Rinow for a connected Riemannian manifold of arbitrary finite
dimension. The metric in the compactness clause has the manifold topology
and the Riemannian length distance. -/
def hopfRinowType : Prop :=
  ∀ {n : ℕ} {M : Type u} [t : TopologicalSpace M] [ConnectedSpace M]
    (S : SmoothManifold n .euclidean M) (g : RiemannianMetric S)
    (C : Connection (tangentBundle S)), IsLeviCivita g C →
    (LengthMetricComplete g ↔ GeodesicallyComplete S C) ∧
    (LengthMetricComplete g ↔
      ∃ d : MetricSpace M,
        d.toUniformSpace.toTopologicalSpace = t ∧
        (∀ p q : M, @dist M d.toDist p q = lengthDistance g p q) ∧
        (∀ K : Set M, IsClosed K → @Bornology.IsBounded M d.toBornology K → IsCompact K)) ∧
    (LengthMetricComplete g →
      ∃ F : CurveFamily (Phase S), IsMaximalFamily S C F ∧
        ∀ p : M, MinimizingGeodesicsFrom g C F p) ∧
    (∀ (F : CurveFamily (Phase S)), IsMaximalFamily S C F →
      ∀ p : M, FullExponentialAt F p → LengthMetricComplete g)

/-- Boundedness with respect to any compatible length metric agrees with
having a finite distance bound from the chosen center. -/
def boundedIffType : Prop :=
  ∀ {n : ℕ} {M : Type u} [t : TopologicalSpace M]
    {S : SmoothManifold n .euclidean M} (g : RiemannianMetric S)
    (d : MetricSpace M), d.toUniformSpace.toTopologicalSpace = t →
    (∀ x y : M, @dist M d.toDist x y = lengthDistance g x y) →
    ∀ (p : M) (K : Set M),
      @Bornology.IsBounded M d.toBornology K ↔
        ∃ R : ℝ, ∀ q ∈ K, lengthDistance g p q ≤ R

/-- An actual time-one minimizing initial vector exists at every pair in
the complete case, for any maximal geodesic family. -/
def minimizingInitialVectorExistsType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] [ConnectedSpace M]
    {S : SmoothManifold n .euclidean M} (g : RiemannianMetric S)
    (C : Connection (tangentBundle S)), IsLeviCivita g C →
    LengthMetricComplete g →
    ∀ (F : CurveFamily (Phase S)), IsMaximalFamily S C F →
      ∀ p q : M, ∃ v, MinimizingInitialVector g F p q v

end Geo0701Specs.C0301
