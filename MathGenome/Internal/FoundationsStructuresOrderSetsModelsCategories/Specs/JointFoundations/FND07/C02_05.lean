import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND07.C02_04
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND07.Diamond

universe u

namespace Specs.JointFoundations.FND07

def distributive_laws_iff : Prop :=
  ∀ (L : Type u) [Lattice L] [Nonempty L],
    (∀ x y z : L, x ⊓ (y ⊔ z) = (x ⊓ y) ⊔ (x ⊓ z)) ↔
    (∀ x y z : L, x ⊔ (y ⊓ z) = (x ⊔ y) ⊓ (x ⊔ z))

def diamond_sublattice : Prop :=
  ∀ {L : Type u} [Lattice L] [Nonempty L] {o i a b c : L}, DiamondTable o i a b c →
    [o, i, a, b, c].Nodup ∧
    ∀ x ∈ ({o, i, a, b, c} : Set L), ∀ y ∈ ({o, i, a, b, c} : Set L),
      x ⊓ y ∈ ({o, i, a, b, c} : Set L) ∧ x ⊔ y ∈ ({o, i, a, b, c} : Set L)

def distributive_iff_no_pentagon_no_diamond : Prop :=
  ∀ (L : Type u) [Lattice L] [Nonempty L],
    (∀ x y z : L, x ⊓ (y ⊔ z) = (x ⊓ y) ⊔ (x ⊓ z)) ↔
    (¬ ∃ o p q i r : L, IsPentagon o p q i r) ∧
    (¬ ∃ o i a b c : L, DiamondTable o i a b c)

end Specs.JointFoundations.FND07
