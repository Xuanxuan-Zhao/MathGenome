import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.EndHomogeneous

open Cardinal Order
universe u
namespace JointFoundations.FND03

/-- The finite-arity partition relation for the successor of an iterated power set. -/
def PartitionSpec : Prop :=
  ∀ (κ : Cardinal.{u}), ℵ₀ ≤ κ → ∀ (r : ℕ), 0 < r →
  ∀ (C : Type u), #C ≤ κ →
  let X := points (finiteBeth κ (r - 1))
  ∀ f : {s : Finset X // s.card = r} → C,
    ∃ (H : Set X) (c : C), #H = succ κ ∧
      ∀ s : Finset X, ∀ hs : s.card = r, (∀ x ∈ s, x ∈ H) → f ⟨s, hs⟩ = c

end JointFoundations.FND03
