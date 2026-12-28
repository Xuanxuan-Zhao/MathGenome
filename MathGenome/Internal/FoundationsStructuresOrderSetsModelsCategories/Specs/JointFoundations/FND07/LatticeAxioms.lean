import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND07.OrderData

universe u
namespace Specs.JointFoundations.FND07

/-- The two operations are supplied in join, meet order. -/
def BinaryLatticeLaws {α : Type u} (j m : α → α → α) : Prop :=
  (∀ x y, j x y = j y x) ∧
  (∀ x y z, j (j x y) z = j x (j y z)) ∧
  (∀ x, j x x = x) ∧
  (∀ x y, m x y = m y x) ∧
  (∀ x y z, m (m x y) z = m x (m y z)) ∧
  (∀ x, m x x = x) ∧
  (∀ x y, m x (j x y) = x) ∧
  (∀ x y, j x (m x y) = x)

def lawsOfBinaryBoundsType : Prop :=
  ∀ {α : Type u} [Nonempty α] [PartialOrder α] (j m : α → α → α),
    (∀ x y, IsJoin {x, y} (j x y)) →
    (∀ x y, IsMeet {x, y} (m x y)) →
    BinaryLatticeLaws j m

def orderOfBinaryLawsType : Prop :=
  ∀ {α : Type u} [Nonempty α] (j m : α → α → α),
    BinaryLatticeLaws j m →
    ∃ ord : PartialOrder α,
      letI := ord
      (∀ x y, x ≤ y ↔ m x y = x) ∧
      (∀ x y, x ≤ y ↔ j x y = y) ∧
      (∀ x y, IsJoin {x, y} (j x y)) ∧
      (∀ x y, IsMeet {x, y} (m x y))

end Specs.JointFoundations.FND07
