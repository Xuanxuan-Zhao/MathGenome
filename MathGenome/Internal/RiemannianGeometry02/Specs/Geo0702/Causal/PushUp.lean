import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Causal.Relations

set_option autoImplicit false

namespace Specs.Geo0702.Causal.PushUp

open SmoothManifolds.AtlasData (SmoothManifold)
open Specs.Geo0702.Causal.Conventions Specs.Geo0702.Causal.Relations
open Set

universe u

/-- A chronological segment followed by a causal segment gives chronology. -/
def ChronologicalThenCausalType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (X : Spacetime S) {p r q : M},
    Chronological X p r → CausalReachable X r q → Chronological X p q

/-- A causal segment followed by a chronological segment gives chronology. -/
def CausalThenChronologicalType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (X : Spacetime S) {p r q : M},
    CausalReachable X p r → Chronological X r q → Chronological X p q

/-- Without chronology between the endpoints, no ordered subarc endpoints
are chronologically related. Pauses and degenerate intervals are allowed. -/
def NoChronologicalSubarcType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (X : Spacetime S) {p q : M} {c : ℝ → M} {a b : ℝ},
    IsFutureCausalOn X.timeOrientation c a b → c a = p → c b = q →
    ¬ Chronological X p q →
    ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t → ¬ Chronological X (c s) (c t)

end Specs.Geo0702.Causal.PushUp
