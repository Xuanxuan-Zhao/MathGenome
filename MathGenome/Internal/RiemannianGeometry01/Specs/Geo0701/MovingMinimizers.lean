import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.C0301
import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.EndpointInverse

set_option autoImplicit false

namespace Geo0701Specs.MovingMinimizers

open SmoothManifolds.AtlasData SmoothManifolds.TangentData SmoothManifolds.MaximalFlowData
open P202.MetricData P202.ConnectionData P202.GeodesicData P202.LeviCivitaData
  P202.CompletenessData P202.CutCriterionData P202.ExponentialJacobiData
open Specs.Geo0701.EndpointInverse
open scoped Topology

universe u

/-- All minimizing initial phases of sufficiently nearby endpoint pairs belong to
any prescribed neighborhood of the given unique regular minimizing phase. -/
def eventuallyMinimizersMemType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] [ConnectedSpace M]
    (S : SmoothManifold n .euclidean M) (g : RiemannianMetric S)
    (C : Connection (tangentBundle S)) (F : CurveFamily (Phase S)),
    IsLeviCivita g C → IsMaximalFamily S C F → LengthMetricComplete g →
    ∀ (p q : M) (v : TangentSpace S p), p ≠ q →
      MinimizingInitialVector g F p q v →
      (∀ z, MinimizingInitialVector g F p q z → z = v) →
      Function.Bijective (fiberDifferential S F p v) →
      ∀ O ∈ 𝓝 (⟨p, v⟩ : Phase S),
        ∀ᶠ xy : M × M in 𝓝 (p, q),
          ∀ z, MinimizingInitialVector g F xy.1 xy.2 z →
            (⟨xy.1, z⟩ : Phase S) ∈ O

/-- One smooth endpoint inverse supplies the unique regular minimizing phase
throughout an open neighborhood of the given pair. -/
def localMinimizingInverseType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] [ConnectedSpace M]
    (S : SmoothManifold n .euclidean M) (g : RiemannianMetric S)
    (C : Connection (tangentBundle S)) (F : CurveFamily (Phase S)),
    IsLeviCivita g C → IsMaximalFamily S C F → LengthMetricComplete g →
    ∀ (p q : M) (v : TangentSpace S p), p ≠ q →
      MinimizingInitialVector g F p q v →
      (∀ z, MinimizingInitialVector g F p q z → z = v) →
      Function.Bijective (fiberDifferential S F p v) →
      ∃ (h : OpenPartialHomeomorph (Phase S) (M × M)) (U : Set (M × M)),
        (⟨p, v⟩ : Phase S) ∈ h.source ∧ IsEndpointInverse S F h ∧
        IsOpen U ∧ (p, q) ∈ U ∧ U ⊆ h.target ∧
        ∀ xy ∈ U, ∀ z : TangentSpace S xy.1,
          MinimizingInitialVector g F xy.1 xy.2 z ↔
            (⟨xy.1, z⟩ : Phase S) = h.symm xy

end Geo0701Specs.MovingMinimizers
