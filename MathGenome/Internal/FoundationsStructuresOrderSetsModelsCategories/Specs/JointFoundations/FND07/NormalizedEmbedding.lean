import Mathlib.Algebra.Order.Hom.Monoid
import Mathlib.Basic.Real.Basic

namespace Specs.JointFoundations.FND07

def exists_normalized_embedding : Prop :=
  ∀ {G : Type*} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G] [Nontrivial G],
    (∀ x y : G, 0 < x → 0 < y → ∃ n : ℤ, 1 ≤ n ∧ y ≤ n • x) →
    ∀ u : G, 0 < u →
      ∃ r : G →+o ℝ, Function.Injective r ∧ (∀ x y, r x ≤ r y ↔ x ≤ y) ∧ r u = 1

end Specs.JointFoundations.FND07
