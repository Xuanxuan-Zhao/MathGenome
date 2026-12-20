import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Causal.Relations
import Mathlib.Basic.ENNReal.Basic

set_option autoImplicit false

namespace Specs.Geo0702.Causal.GlobalHyperbolicity

open _root_.SmoothManifolds.AtlasData (SmoothManifold)
open Specs.Geo0702.Causal.Conventions Specs.Geo0702.Causal.Relations
open Set

universe u

variable {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}

/-- The causal future of a point, including the point itself. -/
def causalFuture (X : Spacetime S) (p : M) : Set M :=
  {q | CausalReachable X p q}

/-- The causal past of a point, including the point itself. -/
def causalPast (X : Spacetime S) (q : M) : Set M :=
  {p | CausalReachable X p q}

/-- The directed causal relation as a subset of the product. -/
def causalRelation (X : Spacetime S) : Set (M × M) :=
  {pq | CausalReachable X pq.1 pq.2}

def causalDiamond (X : Spacetime S) (p q : M) : Set M :=
  causalFuture X p ∩ causalPast X q

/-- An open set that contains each causal arc with both endpoints in the set. -/
def IsCausallyConvex (X : Spacetime S) (U : Set M) : Prop :=
  IsOpen U ∧
    ∀ (a b : ℝ) (c : ℝ → M), IsFutureCausalOn X.timeOrientation c a b →
      c a ∈ U → c b ∈ U → MapsTo c (Icc a b) U

def StronglyCausal (X : Spacetime S) : Prop :=
  ∀ (p : M) (U : Set M), IsOpen U → p ∈ U →
    ∃ V : Set M, IsCausallyConvex X V ∧ p ∈ V ∧ V ⊆ U

def GloballyHyperbolic (X : Spacetime S) : Prop :=
  StronglyCausal X ∧ ∀ p q : M, IsCompact (causalDiamond X p q)

/-- The supremum of lengths of all future causal arcs from `p` to `q`.
The supremum of an empty family is zero in `ENNReal`. -/
noncomputable def timeSeparation (X : Spacetime S) (p q : M) : ENNReal :=
  sSup {L | ∃ (a b : ℝ) (c : ℝ → M),
    IsFutureCausalOn X.timeOrientation c a b ∧ c a = p ∧ c b = q ∧
      L = ENNReal.ofReal (lorentzianLength X.metric.toPseudoMetric c a b)}

abbrev causalFutureType := type_of% (@causalFuture)
abbrev causalPastType := type_of% (@causalPast)
abbrev causalRelationType := type_of% (@causalRelation)
abbrev causalDiamondType := type_of% (@causalDiamond)
abbrev IsCausallyConvexType := type_of% (@IsCausallyConvex)
abbrev StronglyCausalType := type_of% (@StronglyCausal)
abbrev GloballyHyperbolicType := type_of% (@GloballyHyperbolic)
abbrev timeSeparationType := type_of% (@timeSeparation)

def TimeSeparationZeroOfNotCausalReachable : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (X : Spacetime S) (p q : M), ¬ CausalReachable X p q → timeSeparation X p q = 0

end Specs.Geo0702.Causal.GlobalHyperbolicity
