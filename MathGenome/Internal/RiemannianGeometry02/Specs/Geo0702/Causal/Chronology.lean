import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Causal.Relations
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Causal.NormalData

set_option autoImplicit false

namespace Specs.Geo0702.Causal.Chronology

open SmoothManifolds.AtlasData SmoothManifolds.MaximalFlowData
open P202.ConnectionData P202.GeodesicData P202.MetricData
open _root_.Geo0701.PseudoMetricData.Specs (IsLeviCivita)
open Specs.Geo0702.Causal.Conventions Specs.Geo0702.Causal.Relations
open Specs.Geo0702.Causal.NormalData
open Set

universe u

variable {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}

/-- Timelike reachability by an entire connector contained in the indicated set. -/
def TimelikeReachableIn {g : LorentzMetric S} (o : TimeOrientation g)
    (U : Set M) (p q : M) : Prop :=
  ∃ (a b : ℝ) (c : ℝ → M), IsFutureTimelikeOn o c a b ∧
    MapsTo c (Icc a b) U ∧ c a = p ∧ c b = q

def CausalReflexiveType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (X : Spacetime S) (p : M), CausalReachable X p p

def CausalTransitiveType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (X : Spacetime S) {p q r : M},
    CausalReachable X p q → CausalReachable X q r → CausalReachable X p r

def ChronologicalTransitiveType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (X : Spacetime S) {p q r : M},
    Chronological X p q → Chronological X q r → Chronological X p r

def ChronologicalCausalType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (X : Spacetime S) {p q : M}, Chronological X p q → CausalReachable X p q

def LocalChronologyType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    {g : LorentzMetric S} {C : Connection (tangentBundle S)}
    {F : CurveFamily (Phase S)} {U : Set M}
    (N : ConvexNormalNeighborhood C F U) (o : TimeOrientation g),
    IsLeviCivita g.toPseudoMetric C → ∀ (p q : U),
      TimelikeReachableIn o U p q ↔ N.log p q ∈ o.future p

def NearbyTimelikeType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (X : Spacetime S) (p : M),
    p ∈ closure (chronologicalPast X p \ {p}) ∧
      p ∈ closure (chronologicalFuture X p \ {p})

def ChronologicalOpenType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (X : Spacetime S), IsOpen {z : M × M | Chronological X z.1 z.2}

end Specs.Geo0702.Causal.Chronology
