import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND07.ClosedElements

namespace JointFoundations.FND07.Specs

universe u

-- An interior operator is a closure on the dual. Dualizing its fixed
-- lattice again restores the ambient order on the fixed elements.

def closureFixedLattice : Prop :=
  ∀ {L : Type u} [CompleteLattice L] (c : ClosureOperator L),
    GaloisConnection c.toCloseds (Subtype.val : c.Closeds → L) ∧
    ∀ S : Set c.Closeds,
      (sInf S).val = sInf (Subtype.val '' S) ∧
      (sSup S).val = c (sSup (Subtype.val '' S))

def uniqueClosureOfInfClosed : Prop :=
  ∀ {L : Type u} [CompleteLattice L] (C : Set L)
    (_h : ∀ S : Set L, S ⊆ C → sInf S ∈ C),
    ⊤ ∈ C ∧ ∃! c : ClosureOperator L, ∀ x : L, c x = x ↔ x ∈ C

def interiorFixedLattice : Prop :=
  ∀ {L : Type u} [CompleteLattice L] (i : ClosureOperator Lᵒᵈ),
    let incl : i.Closedsᵒᵈ → L := fun y => OrderDual.ofDual (OrderDual.ofDual y).val
    GaloisConnection incl (fun x : L => OrderDual.toDual (i.toCloseds (OrderDual.toDual x))) ∧
    ∀ S : Set i.Closedsᵒᵈ,
      incl (sSup S) = sSup (incl '' S) ∧
      incl (sInf S) = OrderDual.ofDual (i (OrderDual.toDual (sInf (incl '' S))))

def uniqueInteriorOfSupClosed : Prop :=
  ∀ {L : Type u} [CompleteLattice L] (C : Set L)
    (_h : ∀ S : Set L, S ⊆ C → sSup S ∈ C),
    ⊥ ∈ C ∧ ∃! i : ClosureOperator Lᵒᵈ,
      ∀ x : L, OrderDual.ofDual (i (OrderDual.toDual x)) = x ↔ x ∈ C

end JointFoundations.FND07.Specs
