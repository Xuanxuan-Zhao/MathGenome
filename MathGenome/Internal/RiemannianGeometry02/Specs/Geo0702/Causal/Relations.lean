import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Causal.Conventions

set_option autoImplicit false

namespace Specs.Geo0702.Causal.Relations

open _root_.SmoothManifolds.AtlasData (SmoothManifold)
open Specs.Geo0702.Causal.Conventions
open Set

universe u

variable {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}

/-- Chronological reachability by a future timelike connector on a nondegenerate
compact interval. -/
def Chronological (X : Spacetime S) (p q : M) : Prop :=
  ∃ (a b : ℝ) (c : _root_.Geo0702.BasedPath S a b p q),
    IsFutureTimelikeConnector X.timeOrientation c

/-- Causal reachability by a locally Lipschitz future causal curve with the
specified ordered endpoints. The compact parameter interval may be a singleton. -/
def CausalReachable (X : Spacetime S) (p q : M) : Prop :=
  ∃ (a b : ℝ) (c : ℝ → M),
    IsFutureCausalOn X.timeOrientation c a b ∧ c a = p ∧ c b = q

def chronologicalFuture (X : Spacetime S) (p : M) : Set M :=
  {q | Chronological X p q}

def chronologicalPast (X : Spacetime S) (p : M) : Set M :=
  {q | Chronological X q p}

abbrev ChronologicalType := type_of% (@Chronological)
abbrev CausalReachableType := type_of% (@CausalReachable)
abbrev chronologicalFutureType := type_of% (@chronologicalFuture)
abbrev chronologicalPastType := type_of% (@chronologicalPast)

end Specs.Geo0702.Causal.Relations
