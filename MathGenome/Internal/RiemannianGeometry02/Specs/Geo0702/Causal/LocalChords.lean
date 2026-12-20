import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Causal.NormalNeighborhoods
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Causal.AuxiliaryLength
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Instances.EReal.Lemmas

set_option autoImplicit false

namespace Specs.Geo0702.Causal.LocalChords

open SmoothManifolds.AtlasData SmoothManifolds.MaximalFlowData
open P202.ConnectionData P202.GeodesicData P202.MetricData
open P202.CompleteExponentialData (lengthDistance)
open Geo0701.PseudoMetricData.Specs (IsLeviCivita)
open Specs.Geo0702.Causal.Conventions Specs.Geo0702.Causal.NormalData
open Set Filter

universe u

variable {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
  {g : LorentzMetric S} {C : Connection (tangentBundle S)} {F : CurveFamily (Phase S)}

/-- One smaller coordinate neighborhood and its containing convex normal time neighborhood. -/
structure ChordNeighborhood (o : TimeOrientation g) (h : RiemannianMetric S)
    (C : Connection (tangentBundle S)) (F : CurveFamily (Phase S)) where
  small : Set M
  normal : Set M
  small_open : IsOpen small
  compact_closure : IsCompact (closure small)
  closure_subset : closure small ⊆ normal
  data : ConvexNormalNeighborhood C F normal
  timeChart : IsInTimeChart o h normal

/-- Consecutive dyadic nodes of level `m` subdivide the closed unit interval. -/
noncomputable def dyadicNode (m : ℕ) (i : Fin (2 ^ m + 1)) : ℝ :=
  (i.val : ℝ) / (2 : ℝ) ^ m

/-- The radial chord length, extended by the same square-root formula to all endpoint pairs. -/
noncomputable def chordLength {U : Set M} (N : ConvexNormalNeighborhood C F U)
    (g : LorentzMetric S) (p q : M) : ℝ :=
  Real.sqrt (-N.logEnergy g.toPseudoMetric p q)

def ChordContinuous : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    {C : Connection (tangentBundle S)} {F : CurveFamily (Phase S)} {U : Set M}
    (N : ConvexNormalNeighborhood C F U) (g : LorentzMetric S),
    ContinuousOn (fun z : M × M => chordLength N g z.1 z.2) (U ×ˢ U)

/-- Finite local comparison for uniformly convergent future causal arcs. The
cover is fixed before choosing the dyadic level or the approximating sequence. -/
def DyadicLocalBounds : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (X : Spacetime S) (h : RiemannianMetric S) (c : ℝ → M),
    IsFutureCausalOn X.timeOrientation c 0 1 →
    ∃ (C : Connection (tangentBundle S)) (F : CurveFamily (Phase S)) (k : ℕ)
      (W : Fin k → ChordNeighborhood X.timeOrientation h C F),
      IsLeviCivita X.metric.toPseudoMetric C ∧
      c '' Icc 0 1 ⊆ ⋃ i, (W i).small ∧
      ∃ m₀ : ℕ, ∀ m ≥ m₀, ∃ select : Fin (2 ^ m) → Fin k,
        (∀ i, let a := dyadicNode m i.castSucc
              let b := dyadicNode m i.succ
              MapsTo c (Icc a b) (W (select i)).small ∧
                (W (select i)).data.log (c a) (c b) ∈ X.timeOrientation.closedFuture (c a)) ∧
        ∀ cseq : ℕ → ℝ → M, (∀ j, IsFutureCausalOn X.timeOrientation (cseq j) 0 1) →
          (∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
            lengthDistance h (cseq j t) (c t) < ε) →
          limsup (fun j => (lorentzianLength X.metric.toPseudoMetric (cseq j) 0 1 : EReal))
            atTop ≤
            ((∑ i : Fin (2 ^ m), chordLength (W (select i)).data X.metric
              (c (dyadicNode m i.castSucc)) (c (dyadicNode m i.succ))) : EReal)

end Specs.Geo0702.Causal.LocalChords
