import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.Spaces
import Mathlib.Algebra.Group.End
import Mathlib.Algebra.Group.Subgroup.Lattice

namespace PC2D1.FND06.C04_06.Expected
universe u

def generation : Prop :=
  ∀ {X : Type u} [MeasurableSpace X] [StandardBorelSpace X] (E : X → X → Prop),
    Equivalence E → MeasurableSet {p : X × X | E p.1 p.2} →
    (∀ x, Set.Countable {y | E x y}) →
    ∃ (G : Subgroup (Equiv.Perm X)) (S : Set (Equiv.Perm X)),
      Countable G ∧ Subgroup.closure S = G ∧
      (∀ g ∈ S, g ≠ 1 ∧ Function.Involutive g) ∧
      (∀ g ∈ G, Measurable g ∧ Measurable (g⁻¹ : Equiv.Perm X)) ∧
      ∀ x y, E x y ↔ ∃ g ∈ G, g x = y

end PC2D1.FND06.C04_06.Expected
