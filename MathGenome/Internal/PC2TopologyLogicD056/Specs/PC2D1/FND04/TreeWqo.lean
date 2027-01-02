import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.MinimalBad

namespace PC2D1.FND04.TreeWqo.Spec
open BinaryTrees MinimalBad

/-- The later embedding indices of some term are unbounded. -/
def subtree_successors : Prop :=
  ∀ f, Minimal f → ∀ g : Nat → Tree, (∀ j, ∃ i, ProperSubtree (g j) (f i)) →
    ∃ j, ∀ n : Nat, ∃ k, n < k ∧ j < k ∧ Embeds (g j) (g k)

def subtree_subsequence : Prop :=
  ∀ f, Minimal f → ∀ g : Nat → Tree, (∀ j, ∃ i, ProperSubtree (g j) (f i)) →
    ∃ p : Nat → Nat, ∀ j k, j < k →
      p j < p k ∧ Embeds (g (p j)) (g (p k))

def tree_wqo : Prop :=
  ∀ f : Nat → Tree, ∃ i j, i < j ∧ Embeds (f i) (f j)

end PC2D1.FND04.TreeWqo.Spec
