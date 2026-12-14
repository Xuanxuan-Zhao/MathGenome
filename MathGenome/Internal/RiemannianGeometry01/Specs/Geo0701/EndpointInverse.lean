import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.EndpointDerivative

set_option autoImplicit false

namespace Specs.Geo0701.EndpointInverse

open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.MapData
  SmoothManifolds.TangentData SmoothManifolds.MaximalFlowData
open P202.MetricData P202.ConnectionData P202.GeodesicData P202.LeviCivitaData
  P202.ExponentialData P202.ConvexNormalData P202.ExponentialJacobiData

universe u

/-- A smooth inverse branch of the time-one endpoint map on regular vectors. -/
def IsEndpointInverse {n : ℕ} {M : Type u} [TopologicalSpace M]
    (S : SmoothManifold n .euclidean M) (F : CurveFamily (Phase S))
    (h : OpenPartialHomeomorph (Phase S) (M × M)) : Prop :=
  h.source ⊆ exponentialDomain F ∧
  Set.EqOn h (endpointMap S F) h.source ∧
  ManifoldSmoothOn (phaseManifold S).smoothStructure.val (endpointAtlas S) h h.source ∧
  ManifoldSmoothOn (endpointAtlas S) (phaseManifold S).smoothStructure.val h.symm h.target ∧
  (∀ w ∈ h.source, Function.Bijective (fiberDifferential S F w.1 w.2)) ∧
  ∀ xy ∈ h.target,
    (h.symm xy).1 = xy.1 ∧
    fiberExponential F (h.symm xy).1 (h.symm xy).2 = xy.2

def localInverse : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M]
    (S : SmoothManifold n .euclidean M) (g : RiemannianMetric S)
    (C : Connection (tangentBundle S)) (F : CurveFamily (Phase S)),
    IsLeviCivita g C → IsMaximalFamily S C F →
    ∀ w : Phase S, w ∈ exponentialDomain F →
      Function.Bijective (fiberDifferential S F w.1 w.2) →
      ∃ h : OpenPartialHomeomorph (Phase S) (M × M),
        w ∈ h.source ∧ IsEndpointInverse S F h

def localInverseAtZero : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M]
    (S : SmoothManifold n .euclidean M) (g : RiemannianMetric S)
    (C : Connection (tangentBundle S)) (F : CurveFamily (Phase S)),
    IsLeviCivita g C → IsMaximalFamily S C F → ∀ p : M,
      ∃ h : OpenPartialHomeomorph (Phase S) (M × M),
        (⟨p, 0⟩ : Phase S) ∈ h.source ∧ IsEndpointInverse S F h ∧
        (p, p) ∈ h.target ∧ h.symm (p, p) = (⟨p, 0⟩ : Phase S)

end Specs.Geo0701.EndpointInverse
