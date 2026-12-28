import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND07.ClosedElements

namespace JointFoundations.FND07

universe u
variable {L : Type u} [CompleteLattice L] (c : ClosureOperator L)

theorem closureLeast (x : L) : IsLeast {y : L | x ≤ y ∧ c y = y} (c x) :=
  ⟨⟨c.le_closure x, c.idempotent x⟩, fun _ hy =>
    c.closure_min hy.1 (c.isClosed_iff.mpr hy.2)⟩

theorem closureAdjunction :
    GaloisConnection c.toCloseds (Subtype.val : c.Closeds → L) :=
  c.gi.gc

-- The insertion's choice keeps the ambient infimum as its underlying value.
theorem closedInf (S : Set c.Closeds) :
    (sInf S).val = sInf (Subtype.val '' S) := rfl

theorem closedSup (S : Set c.Closeds) :
    (sSup S).val = c (sSup (Subtype.val '' S)) := rfl

end JointFoundations.FND07
