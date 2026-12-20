import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Causal.NormalData
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Causal.PseudoConnection

set_option autoImplicit false

namespace Specs.Geo0702.Causal.PseudoGauss

open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.TangentData
  SmoothManifolds.MaximalFlowData
open P202.ConnectionData P202.GeodesicData P202.ExponentialData
  P202.ExponentialJacobiData P202.MetricData
open _root_.Geo0701.PseudoMetricData.Specs (PseudoMetric IsLeviCivita)
open Specs.Geo0702.Causal.NormalData
open Set

universe u

/-- The canonical fiber differential sends the radius to terminal velocity. -/
def TerminalVelocityType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (C : Connection (tangentBundle S)) (F : CurveFamily (Phase S)),
    IsMaximalFamily S C F → ∀ (p : M) (v : TangentSpace S p),
    (⟨p, v⟩ : Phase S) ∈ exponentialDomain F →
    fiberDifferential S F p v v = (F.curve ⟨p, v⟩ 1).2

/-- Gauss's identity throughout the time-one domain, at singular values as well. -/
def PairingType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (g : PseudoMetric S) (C : Connection (tangentBundle S)), IsLeviCivita g C →
    ∀ (F : CurveFamily (Phase S)), IsMaximalFamily S C F →
    ∀ (p : M) (v : TangentSpace S p), (⟨p, v⟩ : Phase S) ∈ exponentialDomain F →
    ∀ w : TangentSpace S p,
    g.form (fiberExponential F p v) (fiberDifferential S F p v v)
      (fiberDifferential S F p v w) = g.form p v w

/-- The signed squared length and differential of radial energy.
The differential is expressed in every chart containing the endpoint. -/
def EnergyType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (g : PseudoMetric S) {C : Connection (tangentBundle S)}, IsLeviCivita g C →
    ∀ {F : CurveFamily (Phase S)} {U : Set M}
    (N : ConvexNormalNeighborhood C F U) (p q : U),
    g.form q (N.radialVector p q) (N.radialVector p q) = N.logEnergy g p q ∧
    ∀ (d : ModelChart n .euclidean M) (hd : d ∈ S.smoothStructure.val)
      (hq : q.val ∈ d.source),
      let D := (tangentStructure S).fiberCoordinates.equiv d hd q hq
      HasFDerivAt (fun x : Euclidean n => N.logEnergy g p (d.symm ⟨x, mem_univ x⟩))
        (2 • ((g.form q (N.radialVector p q)).comp D.symm.toLinearMap).toContinuousLinearMap)
        (d q).val

/-- The differential of the centered logarithm at the center is the identity,
expressed in base-chart and linear fiber coordinates. -/
def LogDifferentialAtCenterType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    {C : Connection (tangentBundle S)} {F : CurveFamily (Phase S)} {U : Set M}
    (N : ConvexNormalNeighborhood C F U) (p : U)
    (d : ModelChart n .euclidean M) (hd : d ∈ S.smoothStructure.val) (hp : p.val ∈ d.source),
    let D := (tangentStructure S).fiberCoordinates.equiv d hd p hp
    let K := selectedCoordinates S p
    N.log p p = 0 ∧
    HasFDerivAt (fun x : Euclidean n => K (N.log p (d.symm ⟨x, mem_univ x⟩)))
      (D.symm.trans K).toContinuousLinearEquiv.toContinuousLinearMap (d p).val

end Specs.Geo0702.Causal.PseudoGauss
