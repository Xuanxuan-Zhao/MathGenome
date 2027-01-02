import Init

namespace PC2D1.FND04.BinaryTrees

/-- Finite ordered full binary trees, FND-04 before D02-07. -/
inductive Tree where
  | leaf
  | node (left right : Tree)
  deriving DecidableEq

/-- Dive with the entire source, or match both children in order. -/
def Embeds : Tree → Tree → Prop
  | .leaf, _ => True
  | .node _ _, .leaf => False
  | .node s t, .node u v =>
      Embeds (.node s t) u ∨ Embeds (.node s t) v ∨
        (Embeds s u ∧ Embeds t v)
  termination_by structural _ target => target

/-- No strictly increasing pair of indices witnesses embedding. -/
def Bad (trees : Nat → Tree) : Prop :=
  ¬ ∃ i j : Nat, i < j ∧ Embeds (trees i) (trees j)

namespace Spec

def treeType := Type
def treeValue : treeType := Tree
def leafType := Tree
def leafValue : leafType := Tree.leaf
def nodeType := Tree → Tree → Tree
def nodeValue : nodeType := Tree.node
def embedsType := Tree → Tree → Prop
def embedsValue : embedsType := Embeds
def badType := (Nat → Tree) → Prop
def badValue : badType := Bad

end Spec
end PC2D1.FND04.BinaryTrees
