import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Causal.GlobalHyperbolicity

set_option autoImplicit false

namespace Specs.Geo0702.Causal.ClosedOrder

open SmoothManifolds.AtlasData (SmoothManifold)
open Specs.Geo0702.Causal.Conventions (Spacetime)
open Specs.Geo0702.Causal.GlobalHyperbolicity

universe u

/-- The causal relation of a globally hyperbolic spacetime is closed in the product topology. -/
def CausalRelationClosed : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (X : Spacetime S), GloballyHyperbolic X → IsClosed (causalRelation X)

/-- The causal future of each point of a globally hyperbolic spacetime is closed. -/
def CausalFutureClosed : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (X : Spacetime S), GloballyHyperbolic X → ∀ p : M, IsClosed (causalFuture X p)

/-- The causal past of each point of a globally hyperbolic spacetime is closed. -/
def CausalPastClosed : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (X : Spacetime S), GloballyHyperbolic X → ∀ q : M, IsClosed (causalPast X q)

end Specs.Geo0702.Causal.ClosedOrder
