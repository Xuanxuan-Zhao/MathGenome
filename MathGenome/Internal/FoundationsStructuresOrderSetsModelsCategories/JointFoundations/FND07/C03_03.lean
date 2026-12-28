import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND07.C03_03
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND07.ClosedElements

namespace JointFoundations.FND07

universe u
variable {L : Type u} [CompleteLattice L]

theorem closureFixedLattice (c : ClosureOperator L) :
    GaloisConnection c.toCloseds (Subtype.val : c.Closeds → L) ∧
    ∀ S : Set c.Closeds,
      (sInf S).val = sInf (Subtype.val '' S) ∧
      (sSup S).val = c (sSup (Subtype.val '' S)) :=
  ⟨closureAdjunction c, fun S => ⟨closedInf c S, closedSup c S⟩⟩

theorem uniqueClosureOfInfClosed (C : Set L)
    (h : ∀ S : Set L, S ⊆ C → sInf S ∈ C) :
    ⊤ ∈ C ∧ ∃! c : ClosureOperator L, ∀ x : L, c x = x ↔ x ∈ C :=
  by
    have ht : (⊤ : L) ∈ C := by
      simpa using h ∅ (Set.empty_subset C)
    let c := ClosureOperator.ofCompletePred (fun x => x ∈ C)
      (fun S hs => h S (fun _ hx => hs _ hx))
    have hc : ∀ x : L, c x = x ↔ x ∈ C := fun _ => c.isClosed_iff.symm
    refine ⟨ht, c, hc, ?_⟩
    intro d hd
    apply ClosureOperator.ext
    intro x
    exact le_antisymm
      ((closureLeast d x).2 ⟨c.le_closure x, (hd _).2 ((hc _).1 (c.idempotent x))⟩)
      ((closureLeast c x).2 ⟨d.le_closure x, (hc _).2 ((hd _).1 (d.idempotent x))⟩)

theorem interiorFixedLattice (i : ClosureOperator Lᵒᵈ) :
    let incl : i.Closedsᵒᵈ → L := fun y => OrderDual.ofDual (OrderDual.ofDual y).val
    GaloisConnection incl (fun x : L => OrderDual.toDual (i.toCloseds (OrderDual.toDual x))) ∧
    ∀ S : Set i.Closedsᵒᵈ,
      incl (sSup S) = sSup (incl '' S) ∧
      incl (sInf S) = OrderDual.ofDual (i (OrderDual.toDual (sInf (incl '' S)))) :=
  ⟨fun y x => (closureAdjunction i (OrderDual.toDual x) (OrderDual.ofDual y)).symm,
    fun S => ⟨closedInf i S, closedSup i S⟩⟩

theorem uniqueInteriorOfSupClosed (C : Set L)
    (h : ∀ S : Set L, S ⊆ C → sSup S ∈ C) :
    ⊥ ∈ C ∧ ∃! i : ClosureOperator Lᵒᵈ,
      ∀ x : L, OrderDual.ofDual (i (OrderDual.toDual x)) = x ↔ x ∈ C :=
  uniqueClosureOfInfClosed (L := Lᵒᵈ) C h

end JointFoundations.FND07
