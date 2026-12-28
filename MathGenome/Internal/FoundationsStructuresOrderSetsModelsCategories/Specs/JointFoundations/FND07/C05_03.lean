import Mathlib.Algebra.Order.Group.Lattice

namespace Specs.JointFoundations.FND07

universe u

def latticeOrderedGroupIdentities : Prop :=
  ∀ (G : Type u) [Lattice G] [AddCommGroup G] [AddLeftMono G],
    (∀ a b c : G, c + (a ⊓ b) = (c + a) ⊓ (c + b) ∧
      c + (a ⊔ b) = (c + a) ⊔ (c + b)) ∧
    (∀ a b : G, -(a ⊓ b) = (-a) ⊔ (-b) ∧ -(a ⊔ b) = (-a) ⊓ (-b)) ∧
    (∀ x : G, x = (x ⊔ 0) - ((-x) ⊔ 0) ∧ (x ⊔ 0) ⊓ ((-x) ⊔ 0) = 0) ∧
    (∀ a b : G, a + b = (a ⊔ b) + (a ⊓ b)) ∧
    (∀ a b t : G, 0 ≤ a → 0 ≤ b → 0 ≤ t → t ≤ a + b →
      ∃ t₁ t₂ : G, t = t₁ + t₂ ∧ 0 ≤ t₁ ∧ t₁ ≤ a ∧ 0 ≤ t₂ ∧ t₂ ≤ b)

end Specs.JointFoundations.FND07
