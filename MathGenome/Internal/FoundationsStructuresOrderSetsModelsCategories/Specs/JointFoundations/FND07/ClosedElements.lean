import Mathlib.Order.Closure
import Mathlib.Order.GaloisConnection.Basic

namespace JointFoundations.FND07

universe u

/-- The Galois insertion uses the subtype order on the fixed elements. -/
scoped instance closedCompleteLattice {L : Type u} [CompleteLattice L]
    (c : ClosureOperator L) : CompleteLattice c.Closeds :=
  c.gi.liftCompleteLattice

namespace Specs

def closureLeast : Prop :=
  ∀ {L : Type u} [CompleteLattice L] (c : ClosureOperator L) (x : L),
    IsLeast {y : L | x ≤ y ∧ c y = y} (c x)

def closureAdjunction : Prop :=
  ∀ {L : Type u} [CompleteLattice L] (c : ClosureOperator L),
    GaloisConnection c.toCloseds (Subtype.val : c.Closeds → L)

def closedInf : Prop :=
  ∀ {L : Type u} [CompleteLattice L] (c : ClosureOperator L) (S : Set c.Closeds),
    (sInf S).val = sInf (Subtype.val '' S)

def closedSup : Prop :=
  ∀ {L : Type u} [CompleteLattice L] (c : ClosureOperator L) (S : Set c.Closeds),
    (sSup S).val = c (sSup (Subtype.val '' S))

end Specs
end JointFoundations.FND07
