import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.BinaryTrees

namespace PC2D1.FND04.MinimalBad
open BinaryTrees

def treeSize : Tree → Nat
  | .leaf => 1
  | .node s t => treeSize s + treeSize t + 1

def treeCode : Tree → Nat
  | .leaf => 0
  | .node s t => (treeCode s + treeCode t)^2 + treeCode s + 1

def ProperSubtree (s : Tree) : Tree → Prop
  | .leaf => False
  | .node a b => s = a ∨ s = b ∨ ProperSubtree s a ∨ ProperSubtree s b

def Minimal (f : Nat → Tree) : Prop :=
  Bad f ∧ ∀ (n : Nat) (g : Nat → Tree), Bad g → (∀ i, i < n → g i = f i) →
    treeSize (f n) ≤ treeSize (g n)

namespace Spec

def embeds_refl : Prop := ∀ t : Tree, Embeds t t
def embeds_trans : Prop := ∀ s t u : Tree, Embeds s t → Embeds t u → Embeds s u

def exists_minimal : Prop :=
  (∃ f, Bad f) → ∃ f, Minimal f ∧
    ∀ (n : Nat) (g : Nat → Tree), Bad g → (∀ i, i < n → g i = f i) →
      treeSize (g n) = treeSize (f n) → treeCode (f n) ≤ treeCode (g n)

def all_nodes : Prop :=
  ∀ f, Bad f → ∀ i, ∃ a b, f i = Tree.node a b

def subtree_pair : Prop :=
  ∀ f, Minimal f → ∀ g : Nat → Tree, (∀ j, ∃ i, ProperSubtree (g j) (f i)) →
    ∃ j k, j < k ∧ Embeds (g j) (g k)

end Spec
end PC2D1.FND04.MinimalBad
