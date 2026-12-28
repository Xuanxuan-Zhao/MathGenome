import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND07.OrderData
import Mathlib.Data.Finset.Lattice.Fold

universe u

namespace JointFoundations.FND07

theorem idealCarrier_iff :
  ∀ {P : Type u} [PartialOrder P] (S : Set P),
    (∃ I : OrderIdeal P, (I : Set P) = S) ↔
      IsLowerSet S ∧ S.Nonempty ∧ DirectedOn (· ≤ ·) S := by
  intro P _ S
  constructor
  · rintro ⟨I, rfl⟩
    exact ⟨I.lower, I.nonempty, I.directed⟩
  · rintro ⟨hl, hn, hd⟩
    exact ⟨⟨⟨S, hl⟩, hn, hd⟩, rfl⟩

theorem idealClosure_iff :
  ∀ {P : Type u} [Lattice P] [Nonempty P] (S : Set P),
    (∃ I : OrderIdeal P, (I : Set P) = S) ↔
      IsLowerSet S ∧ S.Nonempty ∧ ∀ x ∈ S, ∀ y ∈ S, x ⊔ y ∈ S := by
  intro P _ _ S
  constructor
  · rintro ⟨I, rfl⟩
    exact ⟨I.lower, I.nonempty, fun _ hx _ hy => Order.Ideal.sup_mem hx hy⟩
  · rintro ⟨hl, hn, hs⟩
    exact (idealCarrier_iff S).mpr ⟨hl, hn, fun x hx y hy =>
      ⟨x ⊔ y, hs x hx y hy, le_sup_left, le_sup_right⟩⟩

theorem principalIdealLeast :
  ∀ {P : Type u} [PartialOrder P] (a : P),
    ∃ I : OrderIdeal P, (I : Set P) = principalLower a ∧
      IsLeast {J : OrderIdeal P | a ∈ J} I := by
  intro P _ a
  exact ⟨Order.Ideal.principal a, rfl, Order.Ideal.mem_principal_self,
    fun _ ha => Order.Ideal.principal_le_iff.mpr ha⟩

theorem generatedIdeal :
  ∀ {P : Type u} [Lattice P] [BoundedOrder P] (S : Set P),
    ∃ I : OrderIdeal P, IsLeast {J : OrderIdeal P | S ⊆ (J : Set P)} I ∧
      (I : Set P) = {x : P | ∃ s : Finset P, (↑s : Set P) ⊆ S ∧ x ≤ s.sup id} := by
  classical
  intro P _ _ S
  let T := {x : P | ∃ s : Finset P, (↑s : Set P) ⊆ S ∧ x ≤ s.sup id}
  have hT : ∃ I : OrderIdeal P, (I : Set P) = T := by
    apply (idealClosure_iff T).mpr
    refine ⟨?_, ⟨⊥, ∅, by simp, bot_le⟩, ?_⟩
    · rintro x y hxy ⟨s, hs, hy⟩
      exact ⟨s, hs, hxy.trans hy⟩
    · rintro x ⟨s, hs, hx⟩ y ⟨t, ht, hy⟩
      refine ⟨s ∪ t, ?_, ?_⟩
      · rw [Finset.coe_union]
        exact Set.union_subset hs ht
      · rw [Finset.sup_union]
        exact sup_le_sup hx hy
  obtain ⟨I, hI⟩ := hT
  refine ⟨I, ⟨?_, ?_⟩, hI⟩
  · change S ⊆ (I : Set P)
    rw [hI]
    intro x hx
    exact ⟨{x}, by simpa using hx, by simp⟩
  · intro J hJ
    change S ⊆ (J : Set P) at hJ
    change (I : Set P) ⊆ (J : Set P)
    rw [hI]
    rintro x ⟨s, hs, hx⟩
    apply J.lower hx
    clear hx
    induction s using Finset.induction_on with
    | empty => exact J.bot_mem
    | @insert a s _ ih =>
      rw [Finset.sup_insert]
      exact Order.Ideal.sup_mem (hJ (hs (Finset.mem_insert_self a s)))
        (ih (fun _ hb => hs (Finset.mem_insert_of_mem hb)))

theorem generatedIdealEmpty :
  ∀ {P : Type u} [Lattice P] [BoundedOrder P],
    ∃ I : OrderIdeal P, IsLeast {J : OrderIdeal P | (∅ : Set P) ⊆ (J : Set P)} I ∧
      (I : Set P) = ({⊥} : Set P) := by
  intro P _ _
  obtain ⟨I, hI, h⟩ := principalIdealLeast (⊥ : P)
  refine ⟨I, ⟨Set.empty_subset _, fun J _ => h.2 J.bot_mem⟩, ?_⟩
  rw [hI]
  exact Set.Iic_bot

theorem filterCarrier_iff :
  ∀ {P : Type u} [PartialOrder P] (S : Set P),
    (∃ I : OrderFilter P, (I : Set Pᵒᵈ) = S) ↔
      IsUpperSet S ∧ S.Nonempty ∧ DirectedOn (· ≥ ·) S := by
  intro P _ S
  exact idealCarrier_iff (P := Pᵒᵈ) S

theorem filterClosure_iff :
  ∀ {P : Type u} [Lattice P] [Nonempty P] (S : Set P),
    (∃ I : OrderFilter P, (I : Set Pᵒᵈ) = S) ↔
      IsUpperSet S ∧ S.Nonempty ∧ ∀ x ∈ S, ∀ y ∈ S, x ⊓ y ∈ S := by
  intro P _ _ S
  exact idealClosure_iff (P := Pᵒᵈ) S

theorem principalFilterLeast :
  ∀ {P : Type u} [PartialOrder P] (a : P),
    ∃ I : OrderFilter P, (I : Set Pᵒᵈ) = principalUpper a ∧
      IsLeast {J : OrderFilter P | OrderDual.toDual a ∈ J} I := by
  intro P _ a
  exact principalIdealLeast (P := Pᵒᵈ) a

theorem generatedFilter :
  ∀ {P : Type u} [Lattice P] [BoundedOrder P] (S : Set P),
    ∃ I : OrderFilter P, IsLeast {J : OrderFilter P | S ⊆ (J : Set Pᵒᵈ)} I ∧
      (I : Set Pᵒᵈ) = {x : P | ∃ s : Finset P, (↑s : Set P) ⊆ S ∧ s.inf id ≤ x} := by
  intro P _ _ S
  exact generatedIdeal (P := Pᵒᵈ) S

theorem generatedFilterEmpty :
  ∀ {P : Type u} [Lattice P] [BoundedOrder P],
    ∃ I : OrderFilter P, IsLeast {J : OrderFilter P | (∅ : Set P) ⊆ (J : Set Pᵒᵈ)} I ∧
      (I : Set Pᵒᵈ) = ({⊤} : Set P) := by
  intro P _ _
  exact generatedIdealEmpty (P := Pᵒᵈ)

end JointFoundations.FND07
