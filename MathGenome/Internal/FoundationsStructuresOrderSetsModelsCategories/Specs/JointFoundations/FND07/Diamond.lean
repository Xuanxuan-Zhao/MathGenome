import Mathlib.Order.ModularLattice

namespace Specs.JointFoundations.FND07
universe w

/-- The strict comparisons and the six operations on incomparable pairs
specify the entire inherited lattice table of the five-element diamond. -/
def DiamondTable {L : Type w} [Lattice L] (u v a b c : L) : Prop :=
  u < v ∧ u < a ∧ a < v ∧ u < b ∧ b < v ∧ u < c ∧ c < v ∧
  a ≠ b ∧ b ≠ c ∧ c ≠ a ∧
  a ⊓ b = u ∧ b ⊓ c = u ∧ c ⊓ a = u ∧
  a ⊔ b = v ∧ b ⊔ c = v ∧ c ⊔ a = v

def diamondOfFailureType : Prop :=
  ∀ {L : Type w} [Lattice L] [Nonempty L] [IsModularLattice L] (x y z : L),
    x ⊓ (y ⊔ z) ≠ (x ⊓ y) ⊔ (x ⊓ z) →
    let u := (x ⊓ y) ⊔ (y ⊓ z) ⊔ (z ⊓ x)
    let v := (x ⊔ y) ⊓ (y ⊔ z) ⊓ (z ⊔ x)
    DiamondTable u v ((x ⊔ u) ⊓ v) ((y ⊔ u) ⊓ v) ((z ⊔ u) ⊓ v)

end Specs.JointFoundations.FND07
