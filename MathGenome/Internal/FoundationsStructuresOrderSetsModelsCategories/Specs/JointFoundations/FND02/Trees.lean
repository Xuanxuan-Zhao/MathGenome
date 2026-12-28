import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.Sizes

namespace JointFoundations.FND02.Core

variable {α : Type}

local notation "↑₂" x:max => some (some x)
local notation "↑₃" x:max => some (some (some x))

/-- The tree order is stored in strict form, with smaller nodes earlier. -/
def treeOrder (t r : α) : Form α :=
  relationOn t r ⊓ ball t (eval (some r) none none).not ⊓
    ball t (ball (some t) (ball (↑₂ t)
      ((eval (↑₃ r) (↑₂ none) (some none) ⊓ eval (↑₃ r) (some none) none).imp
        (eval (↑₃ r) (↑₂ none) none))))

def treePredecessors (t r x p : α) : Form α :=
  mem x t ⊓ univ ((mem none (some p)).iff
    (mem none (some t) ⊓ eval (some r) none (some x)))

/-- Only the restriction of the order to each predecessor set must be linear. -/
def isTree (t r : α) : Form α :=
  treeOrder t r ⊓ ball t (exist
    (treePredecessors (↑₂ t) (↑₂ r) (some none) none ⊓
      strictWellOrderOn none (graphRel (↑₂ r))))

/-- On a tree, the predecessors of x are order-isomorphic to the ordinal a.
The relation on the left of the isomorphism is restricted to the predecessors. -/
def nodeLevel (t r x a : α) : Form α :=
  ordinal a ⊓ exist (treePredecessors (some t) (some r) (some x) none ⊓
    exist (relIso (some none) (↑₂ a) none (graphRel (↑₂ r)) memRel))

def treeLevel (t r a s : α) : Form α :=
  ordinal a ⊓ univ ((mem none (some s)).iff
    (nodeLevel (some t) (some r) none (some a)))

/-- An ordinal belongs to the height iff it belongs to some successor level
ordinal. The empty tree has height zero. Innermost slots are a, x, i. -/
def treeHeight (t r h : α) : Form α :=
  ordinal h ⊓ univ ((mem none (some h)).iff
    (bex (some t) (exist (nodeLevel (↑₃ t) (↑₃ r) (some none) none ⊓
      (ordinalLt (↑₂ none) none ⊔ eq (↑₂ none) none)))))

/-- At each index below k there is a nonempty level with cardinal in k. -/
def kappaTree (t r k : α) : Form α :=
  initialOrdinal k ⊓ isTree t r ⊓ treeHeight t r k ⊓
    ball k (exist (treeLevel (↑₂ t) (↑₂ r) (some none) none ⊓
      (empty none).not ⊓ bex (↑₂ k) (cardinalOf (some none) none)))

def treeChain (t r b : α) : Form α :=
  subset b t ⊓ ball b (ball (some b)
    (eq (some none) none ⊔ eval (↑₂ r) (some none) none ⊔ eval (↑₂ r) none (some none)))

def cofinalBranch (t r b : α) : Form α :=
  isTree t r ⊓ treeChain t r b ⊓ exist (treeHeight (some t) (some r) none ⊓
    ball none (bex (↑₂ b) (nodeLevel (↑₃ t) (↑₃ r) none (some none))))

def treeProperty (k : α) : Form α :=
  univ (univ ((kappaTree (some none) none (↑₂ k)).imp
    (exist (cofinalBranch (↑₂ none) (some none) none))))

end JointFoundations.FND02.Core

open JointFoundations.FND02
namespace Specs.JointFoundations.FND02
def treeOrder_type := ∀ {α : Type}, α → α → Form α
def treePredecessors_type := ∀ {α : Type}, α → α → α → α → Form α
def isTree_type := ∀ {α : Type}, α → α → Form α
def nodeLevel_type := ∀ {α : Type}, α → α → α → α → Form α
def treeLevel_type := ∀ {α : Type}, α → α → α → α → Form α
def treeHeight_type := ∀ {α : Type}, α → α → α → Form α
def kappaTree_type := ∀ {α : Type}, α → α → α → Form α
def treeChain_type := ∀ {α : Type}, α → α → α → Form α
def cofinalBranch_type := ∀ {α : Type}, α → α → α → Form α
def treeProperty_type := ∀ {α : Type}, α → Form α
end Specs.JointFoundations.FND02
