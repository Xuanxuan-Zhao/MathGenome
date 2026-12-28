import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND07.OrderData
import Mathlib.Data.Bool.Basic

universe u
namespace Specs.JointFoundations.FND07

abbrev PrimeIdeal (L : Type u) [Lattice L] :=
  {I : OrderIdeal L // I.IsProper ∧ ∀ x y : L, x ⊓ y ∈ I → x ∈ I ∨ y ∈ I}

abbrev PrimeFilter (L : Type u) [Lattice L] :=
  {F : OrderFilter L // F.IsProper ∧ ∀ x y : L,
    OrderDual.toDual (x ⊔ y) ∈ F → OrderDual.toDual x ∈ F ∨ OrderDual.toDual y ∈ F}

def PrimeIdealType := ∀ (L : Type u) [Lattice L], Type u
def PrimeFilterType := ∀ (L : Type u) [Lattice L], Type u

def primeCharacteristicType : Prop :=
  ∀ (L : Type u) [DistribLattice L] [BoundedOrder L],
    ∃ e : PrimeFilter L ≃ BoundedLatticeMap L Bool,
      (∀ F x, e F x = true ↔ OrderDual.toDual x ∈ F.val) ∧
      (∀ f x, OrderDual.toDual x ∈ (e.symm f).val ↔ f x = true)

def primeComplementType : Prop :=
  ∀ (L : Type u) [DistribLattice L] [BoundedOrder L],
    ∃ e : PrimeFilter L ≃ PrimeIdeal L,
      (∀ F x, x ∈ (e F).val ↔ OrderDual.toDual x ∉ F.val) ∧
      (∀ I x, OrderDual.toDual x ∈ (e.symm I).val ↔ x ∉ I.val)

end Specs.JointFoundations.FND07
