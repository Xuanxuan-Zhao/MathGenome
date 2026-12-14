import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.FreeLoops
import Mathlib.Topology.Covering.Basic
import Mathlib.Topology.Covering.Deck

/-! Lifting free homotopies of parametrized loops, for GEO-07, D03.11. -/

namespace Geo0701.DeckLoopLift.Specs

open Geo0701.FreeLoops.Specs
open scoped unitInterval

universe u v

/-- A free homotopy preserves the endpoint relation for the very same deck
transformation, when the starting point of the lift is allowed to move. -/
def exists_lift_to_deck_of_freelyHomotopicType : Prop :=
  ∀ {E : Type u} {M : Type v} [TopologicalSpace E] [TopologicalSpace M]
    {p : E → M}, IsCoveringMap p → ∀ (A : deck p) {α β : Loop M},
    freelyHomotopic α β → ∀ {x : E} (L : C(I, E)),
    (∀ t : I, p (L t) = α.2 t) → L 0 = x → L 1 = A.val x →
    ∃ (y : E) (K : C(I, E)),
      (∀ t : I, p (K t) = β.2 t) ∧ K 0 = y ∧ K 1 = A.val y

/-- A loop having any lift with distinct endpoints is freely nontrivial. -/
def nontrivial_of_lift_endpoints_neType : Prop :=
  ∀ {E : Type u} {M : Type v} [TopologicalSpace E] [TopologicalSpace M]
    {p : E → M}, IsCoveringMap p → ∀ {α : Loop M} (L : C(I, E)),
    (∀ t : I, p (L t) = α.2 t) → L 0 ≠ L 1 → nontrivial α

end Geo0701.DeckLoopLift.Specs
