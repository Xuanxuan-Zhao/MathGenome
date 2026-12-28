import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND07.HolderSup
import Mathlib.Algebra.Order.Hom.Monoid
import Mathlib.Algebra.Group.Subgroup.Basic

open JointFoundations.FND07.HolderSup

namespace Specs.JointFoundations.FND07.C05_05

universe u

def holder : Prop :=
  ∀ {G : Type u} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G] [Nontrivial G],
    (∀ x y : G, 0 < x → 0 < y → ∃ n : ℤ, 1 ≤ n ∧ y ≤ n • x) →
    ∀ a : G, 0 < a →
    ∃ r : G →+o ℝ, Function.Injective r ∧ (∀ x y, r x ≤ r y ↔ x ≤ y) ∧ r a = 1 ∧
      (∀ x, IsLUB (cut a x) (r x) ∧ r x = sSup (cut a x)) ∧
      ∀ s : G →+o ℝ, Function.Injective s → (∀ x y, s x ≤ s y ↔ x ≤ y) → s a = 1 → s = r

def subgroup_archimedean : Prop :=
  ∀ (H : AddSubgroup ℝ) (x y : H), 0 < x → 0 < y →
    ∃ n : ℤ, 1 ≤ n ∧ y ≤ n • x

def zero_group : Prop :=
  ∀ {G : Type u} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G] [Subsingleton G],
    ∃! r : G →+o ℝ, Function.Injective r ∧ (∀ x y, r x ≤ r y ↔ x ≤ y)

end Specs.JointFoundations.FND07.C05_05
