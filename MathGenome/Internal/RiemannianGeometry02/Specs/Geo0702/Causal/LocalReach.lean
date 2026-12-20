import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Causal.RadialInequality
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Causal.ArcRules

set_option autoImplicit false

namespace Specs.Geo0702.Causal.LocalReach

open SmoothManifolds.AtlasData SmoothManifolds.TangentData SmoothManifolds.MaximalFlowData
open P202.ConnectionData P202.GeodesicData P202.MetricData
open Geo0701.PseudoMetricData.Specs (IsLeviCivita)
open Specs.Geo0702.Causal.Conventions Specs.Geo0702.Causal.NormalData
open Set

universe u

/-- A closed-future logarithm gives the affine radial connector with its exact length. -/
def RadialConnectorType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    {g : LorentzMetric S} {C : Connection (tangentBundle S)}
    {F : CurveFamily (Phase S)} {U : Set M}
    (N : ConvexNormalNeighborhood C F U) (o : TimeOrientation g),
    IsLeviCivita g.toPseudoMetric C → ∀ (p q : U), N.log p q ∈ o.closedFuture p →
    let c : ℝ → M := fun t => (F.curve ⟨p.val, N.log p q⟩ t).1
    IsFutureCausalOn o c 0 1 ∧ MapsTo c (Icc 0 1) U ∧ c 0 = p.val ∧ c 1 = q.val ∧
      lorentzianLength g.toPseudoMetric c 0 1 = Real.sqrt (-N.logEnergy g.toPseudoMetric p q)

/-- Every point of a causal arc has a closed-future logarithm at its initial point,
and the radial length bounds the length of that arc. -/
def CausalComparisonType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    {g : LorentzMetric S} {C : Connection (tangentBundle S)}
    {F : CurveFamily (Phase S)} {U : Set M}
    (N : ConvexNormalNeighborhood C F U) (o : TimeOrientation g),
    IsLeviCivita g.toPseudoMetric C → ∀ (c : ℝ → M) (a b : ℝ),
    IsFutureCausalOn o c a b → MapsTo c (Icc a b) U →
      (∀ t ∈ Icc a b, N.log (c a) (c t) ∈ o.closedFuture (c a)) ∧
      lorentzianLength g.toPseudoMetric c a b ≤
        Real.sqrt (-N.logEnergy g.toPseudoMetric (c a) (c b))

/-- Causal reachability within the neighborhood, with coincident endpoints allowed. -/
def ReachabilityType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    {g : LorentzMetric S} {C : Connection (tangentBundle S)}
    {F : CurveFamily (Phase S)} {U : Set M}
    (N : ConvexNormalNeighborhood C F U) (o : TimeOrientation g),
    IsLeviCivita g.toPseudoMetric C → ∀ (p q : U),
      (∃ (c : ℝ → M) (a b : ℝ), IsFutureCausalOn o c a b ∧
        MapsTo c (Icc a b) U ∧ c a = p.val ∧ c b = q.val) ↔
      N.log p q ∈ o.closedFuture p

/-- The centered radial energy is nonincreasing on a causal arc. Its zero set
is an initial interval, expressed by downward closure in the parameter interval. -/
def EnergyMonotonicityType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    {g : LorentzMetric S} {C : Connection (tangentBundle S)}
    {F : CurveFamily (Phase S)} {U : Set M}
    (N : ConvexNormalNeighborhood C F U) (o : TimeOrientation g),
    IsLeviCivita g.toPseudoMetric C → ∀ (c : ℝ → M) (a b : ℝ),
    IsFutureCausalOn o c a b → MapsTo c (Icc a b) U →
    let E : ℝ → ℝ := N.logEnergy g.toPseudoMetric (c a) ∘ c
    AntitoneOn E (Icc a b) ∧ E a = 0 ∧
      ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t → E t = 0 → E s = 0

end Specs.Geo0702.Causal.LocalReach
