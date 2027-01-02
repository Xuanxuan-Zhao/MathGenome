import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.BinaryTrees

namespace PC2D1.FND04.BinaryTrees

abbrev tree := Tree
abbrev leaf : tree := Tree.leaf
abbrev node : tree → tree → tree := Tree.node
abbrev embeds : tree → tree → Prop := Embeds
abbrev bad : (Nat → tree) → Prop := Bad

@[simp] theorem leaf_embeds (t : Tree) : Embeds .leaf t := by
  cases t <;> simp [Embeds]

@[simp] theorem node_not_embeds_leaf (s t : Tree) : ¬ Embeds (.node s t) .leaf := by
  simp [Embeds]

theorem node_embeds_node (s t u v : Tree) :
    Embeds (.node s t) (.node u v) ↔
      Embeds (.node s t) u ∨ Embeds (.node s t) v ∨
        (Embeds s u ∧ Embeds t v) := by
  rw [Embeds]

theorem bad_iff (f : Nat → Tree) :
    Bad f ↔ ∀ i j : Nat, i < j → ¬ Embeds (f i) (f j) := by
  constructor
  · exact fun h i j hij he => h ⟨i, j, hij, he⟩
  · rintro h ⟨i, j, hij, he⟩
    exact h i j hij he

end PC2D1.FND04.BinaryTrees
