import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND07.OrderData
import Mathlib.Order.ModularLattice
import Mathlib.Data.List.Nodup

universe u

namespace Specs.JointFoundations.FND07

/-- The chain and the four inherited operations on the incomparable pairs. -/
def IsPentagon {L : Type u} [Lattice L] (o p q i r : L) : Prop :=
  o < p ∧ p < q ∧ q < i ∧ o < r ∧ r < i ∧
  p ⊓ r = o ∧ q ⊓ r = o ∧ p ⊔ r = i ∧ q ⊔ r = i

def pentagon_sublattice : Prop :=
  ∀ {L : Type u} [Lattice L] [Nonempty L] {o p q i r : L}, IsPentagon o p q i r →
    [o, p, q, i, r].Nodup ∧
    ∀ x ∈ ({o, p, q, i, r} : Set L), ∀ y ∈ ({o, p, q, i, r} : Set L),
      x ⊓ y ∈ ({o, p, q, i, r} : Set L) ∧ x ⊔ y ∈ ({o, p, q, i, r} : Set L)

def modular_iff_no_pentagon : Prop :=
  ∀ (L : Type u) [Lattice L] [Nonempty L],
    IsModularLattice L ↔ ¬ ∃ o p q i r : L, IsPentagon o p q i r

end Specs.JointFoundations.FND07
