import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Causal.NormalData

set_option autoImplicit false

namespace Specs.Geo0702.Causal.EndpointCriterion

open SmoothManifolds.AtlasData SmoothManifolds.MaximalFlowData
open P202.ConnectionData P202.GeodesicData
open _root_.Geo0701.PseudoMetricData.Specs (IsLeviCivita)
open Specs.Geo0702.Causal.Conventions Specs.Geo0702.Causal.NormalData
open Set Filter
open scoped Topology

universe u

variable {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}

/-- Each parameter has a relative neighborhood on which a single normal
logarithm tests every ordered pair of endpoints. The normal neighborhood
can depend on the parameter. -/
def HasLocalClosedFutureLogs (X : Spacetime S) (c : ℝ → M) (J : Set ℝ) : Prop :=
  ∀ t ∈ J, ∃ (W : Set ℝ), W ∈ 𝓝 t ∧
    ∃ (C : Connection (tangentBundle S)) (F : CurveFamily (Phase S)) (U : Set M)
      (N : ConvexNormalNeighborhood C F U),
      IsLeviCivita X.metric.toPseudoMetric C ∧ MapsTo c (J ∩ W) U ∧
      ∀ s ∈ J ∩ W, ∀ r ∈ J ∩ W, s ≤ r →
        N.log (c s) (c r) ∈ X.timeOrientation.closedFuture (c s)

/-- Necessity on every compact subarc contained in convex normal data
for the Lorentz metric's Levi--Civita connection. -/
def ClosedFutureLogOfCausalType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (X : Spacetime S) {C : Connection (tangentBundle S)}
    {F : CurveFamily (Phase S)} {U : Set M} (N : ConvexNormalNeighborhood C F U),
    IsLeviCivita X.metric.toPseudoMetric C →
    ∀ (c : ℝ → M) (J : Set ℝ), IsFutureCausalOnInterval X.timeOrientation c J →
      ∀ a b : ℝ, a ≤ b → Icc a b ⊆ J → MapsTo c (Icc a b) U →
        N.log (c a) (c b) ∈ X.timeOrientation.closedFuture (c a)

/-- The local endpoint test on a single choice of normal data around
each parameter characterizes causal locally Lipschitz curves. -/
def EndpointCriterionType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (X : Spacetime S) (c : ℝ → M) (J : Set ℝ), OrdConnected J →
    LocallyLipschitzInChartsOn S c J →
      (IsFutureCausalOnInterval X.timeOrientation c J ↔ HasLocalClosedFutureLogs X c J)

end Specs.Geo0702.Causal.EndpointCriterion
