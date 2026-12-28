import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND07.OrderData
import Mathlib.Data.Finset.Lattice.Fold

universe u

namespace Specs.JointFoundations.FND07

def idealCarrier_iffType : Prop :=
  ∀ {P : Type u} [PartialOrder P] (S : Set P),
    (∃ I : OrderIdeal P, (I : Set P) = S) ↔
      IsLowerSet S ∧ S.Nonempty ∧ DirectedOn (· ≤ ·) S

def idealClosure_iffType : Prop :=
  ∀ {P : Type u} [Lattice P] [Nonempty P] (S : Set P),
    (∃ I : OrderIdeal P, (I : Set P) = S) ↔
      IsLowerSet S ∧ S.Nonempty ∧ ∀ x ∈ S, ∀ y ∈ S, x ⊔ y ∈ S

def principalIdealLeastType : Prop :=
  ∀ {P : Type u} [PartialOrder P] (a : P),
    ∃ I : OrderIdeal P, (I : Set P) = principalLower a ∧
      IsLeast {J : OrderIdeal P | a ∈ J} I

def generatedIdealType : Prop :=
  ∀ {P : Type u} [Lattice P] [BoundedOrder P] (S : Set P),
    ∃ I : OrderIdeal P, IsLeast {J : OrderIdeal P | S ⊆ (J : Set P)} I ∧
      (I : Set P) = {x : P | ∃ s : Finset P, (↑s : Set P) ⊆ S ∧ x ≤ s.sup id}

def generatedIdealEmptyType : Prop :=
  ∀ {P : Type u} [Lattice P] [BoundedOrder P],
    ∃ I : OrderIdeal P, IsLeast {J : OrderIdeal P | (∅ : Set P) ⊆ (J : Set P)} I ∧
      (I : Set P) = ({⊥} : Set P)

def filterCarrier_iffType : Prop :=
  ∀ {P : Type u} [PartialOrder P] (S : Set P),
    (∃ I : OrderFilter P, (I : Set Pᵒᵈ) = S) ↔
      IsUpperSet S ∧ S.Nonempty ∧ DirectedOn (· ≥ ·) S

def filterClosure_iffType : Prop :=
  ∀ {P : Type u} [Lattice P] [Nonempty P] (S : Set P),
    (∃ I : OrderFilter P, (I : Set Pᵒᵈ) = S) ↔
      IsUpperSet S ∧ S.Nonempty ∧ ∀ x ∈ S, ∀ y ∈ S, x ⊓ y ∈ S

def principalFilterLeastType : Prop :=
  ∀ {P : Type u} [PartialOrder P] (a : P),
    ∃ I : OrderFilter P, (I : Set Pᵒᵈ) = principalUpper a ∧
      IsLeast {J : OrderFilter P | OrderDual.toDual a ∈ J} I

def generatedFilterType : Prop :=
  ∀ {P : Type u} [Lattice P] [BoundedOrder P] (S : Set P),
    ∃ I : OrderFilter P, IsLeast {J : OrderFilter P | S ⊆ (J : Set Pᵒᵈ)} I ∧
      (I : Set Pᵒᵈ) = {x : P | ∃ s : Finset P, (↑s : Set P) ⊆ S ∧ s.inf id ≤ x}

def generatedFilterEmptyType : Prop :=
  ∀ {P : Type u} [Lattice P] [BoundedOrder P],
    ∃ I : OrderFilter P, IsLeast {J : OrderFilter P | (∅ : Set P) ⊆ (J : Set Pᵒᵈ)} I ∧
      (I : Set Pᵒᵈ) = ({⊤} : Set P)

end Specs.JointFoundations.FND07
