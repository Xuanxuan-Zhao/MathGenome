import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.OrdinalDefs

namespace JointFoundations.FND02.Core

variable {α : Type}

local notation "↑₂" x:max => some (some x)
local notation "↑₃" x:max => some (some (some x))

def equipotent (a b : α) : Form α :=
  exist (bijectionOn none (some a) (some b))

def cardinalOf (a k : α) : Form α :=
  ordinal k ⊓ equipotent a k ⊓ ball k (equipotent (some a) none).not

def initialOrdinal (k : α) : Form α :=
  ordinal k ⊓ ball k (equipotent (some k) none).not

def successorCardinal (k l : α) : Form α :=
  initialOrdinal k ⊓ initialOrdinal l ⊓ ordinalLt k l ⊓
    ball l (initialOrdinal none ⊓ ordinalLt (some k) none).not

def inductiveSet (a : α) : Form α :=
  bex a (empty none) ⊓ ball a (bex (some a) (successor (some none) none))

def omegaSet (w : α) : Form α :=
  inductiveSet w ⊓ univ ((inductiveSet none).imp (subset (some w) none))

def omegaOne (l : α) : Form α :=
  exist (omegaSet none ⊓ successorCardinal none (some l))

def omegaTwo (l : α) : Form α :=
  exist (omegaOne none ⊓ successorCardinal none (some l))

def infiniteCardinal (k : α) : Form α :=
  initialOrdinal k ⊓ exist (omegaSet none ⊓ subset none (some k))

/-- The index set is i and the graph f records the summands or factors. -/
def cardinalFamily (i f : α) : Form α :=
  functionGraph f i ⊓ ball i (exist (eval (↑₂ f) (some none) none ⊓ initialOrdinal none))

/-- In the innermost context the slots are x, f(j), j, p. -/
def taggedUnion (i f s : α) : Form α :=
  functionGraph f i ⊓ univ ((mem none (some s)).iff
    (bex (some i) (exist (eval (↑₃ f) (some none) none ⊓
      bex none (pair (↑₂ none) none (↑₃ none))))))

/-- Each entry of the product is a graph g on i with g(j) in f(j). -/
def dependentProduct (i f s : α) : Form α :=
  functionGraph f i ⊓ univ ((mem none (some s)).iff
    (functionGraph none (some i) ⊓ ball (some i)
      (exist (eval (↑₃ f) (some none) none ⊓
        bex none (eval (↑₃ none) (↑₂ none) none)))))

def cardinalSum (i f k : α) : Form α :=
  cardinalFamily i f ⊓ exist (taggedUnion (some i) (some f) none ⊓ cardinalOf none (some k))

def cardinalProduct (i f k : α) : Form α :=
  cardinalFamily i f ⊓ exist (dependentProduct (some i) (some f) none ⊓ cardinalOf none (some k))

def cartesianProduct (a b s : α) : Form α :=
  univ ((mem none (some s)).iff
    (bex (some a) (bex (↑₂ b) (pair (some none) none (↑₂ none)))))

def taggedElement (n : ℕ) (a p : α) : Form α :=
  exist (numeral n none ⊓ bex (some a) (pair (some none) none (↑₂ p)))

def disjointUnion (a b s : α) : Form α :=
  univ ((mem none (some s)).iff
    (taggedElement 0 (some a) none ⊔ taggedElement 1 (some b) none))

def cardinalAdd (a b k : α) : Form α :=
  initialOrdinal a ⊓ initialOrdinal b ⊓
    exist (disjointUnion (some a) (some b) none ⊓ cardinalOf none (some k))

def cardinalMul (a b k : α) : Form α :=
  initialOrdinal a ⊓ initialOrdinal b ⊓
    exist (cartesianProduct (some a) (some b) none ⊓ cardinalOf none (some k))

def functionSet (d c s : α) : Form α :=
  univ ((mem none (some s)).iff (functionGraph none (some d) ⊓
    ball (some d) (bex (↑₂ c) (eval (↑₂ none) (some none) none))))

/-- a raised to b counts functions from b to a. -/
def cardinalPow (a b k : α) : Form α :=
  initialOrdinal a ⊓ initialOrdinal b ⊓
    exist (functionSet (some b) (some a) none ⊓ cardinalOf none (some k))

def cofinalSubset (a s : α) : Form α :=
  ordinal a ⊓ subset s a ⊓ ball a (bex (some s)
    (ordinalLt (some none) none ⊔ eq (some none) none))

def cofinalSize (a k : α) : Form α :=
  exist (cofinalSubset (some a) none ⊓ cardinalOf none (some k))

def cofinality (a k : α) : Form α :=
  cofinalSize a k ⊓ ball k (cofinalSize (some a) none).not

def regularCardinal (k : α) : Form α :=
  infiniteCardinal k ⊓ cofinality k k

def singularCardinal (k : α) : Form α :=
  infiniteCardinal k ⊓ exist (cofinality (some k) none ⊓ (eq none (some k)).not)

def twoPower (k l : α) : Form α :=
  exist (numeral 2 none ⊓ cardinalPow none (some k) (some l))

def CH : L.Sentence :=
  exist (omegaSet none ⊓ exist (omegaOne none ⊓ twoPower (some none) none))

def GCH : L.Sentence :=
  univ ((infiniteCardinal none).imp (exist
    (successorCardinal (some none) none ⊓ twoPower (some none) none)))

end JointFoundations.FND02.Core

open JointFoundations.FND02
namespace Specs.JointFoundations.FND02
def equipotent_type := ∀ {α : Type}, α → α → Form α
def cardinalOf_type := ∀ {α : Type}, α → α → Form α
def initialOrdinal_type := ∀ {α : Type}, α → Form α
def successorCardinal_type := ∀ {α : Type}, α → α → Form α
def inductiveSet_type := ∀ {α : Type}, α → Form α
def omegaSet_type := ∀ {α : Type}, α → Form α
def omegaOne_type := ∀ {α : Type}, α → Form α
def omegaTwo_type := ∀ {α : Type}, α → Form α
def infiniteCardinal_type := ∀ {α : Type}, α → Form α
def cardinalFamily_type := ∀ {α : Type}, α → α → Form α
def taggedUnion_type := ∀ {α : Type}, α → α → α → Form α
def dependentProduct_type := ∀ {α : Type}, α → α → α → Form α
def cardinalSum_type := ∀ {α : Type}, α → α → α → Form α
def cardinalProduct_type := ∀ {α : Type}, α → α → α → Form α
def cartesianProduct_type := ∀ {α : Type}, α → α → α → Form α
def taggedElement_type := ∀ {α : Type}, ℕ → α → α → Form α
def disjointUnion_type := ∀ {α : Type}, α → α → α → Form α
def cardinalAdd_type := ∀ {α : Type}, α → α → α → Form α
def cardinalMul_type := ∀ {α : Type}, α → α → α → Form α
def functionSet_type := ∀ {α : Type}, α → α → α → Form α
def cardinalPow_type := ∀ {α : Type}, α → α → α → Form α
def cofinalSubset_type := ∀ {α : Type}, α → α → Form α
def cofinalSize_type := ∀ {α : Type}, α → α → Form α
def cofinality_type := ∀ {α : Type}, α → α → Form α
def regularCardinal_type := ∀ {α : Type}, α → Form α
def singularCardinal_type := ∀ {α : Type}, α → Form α
def twoPower_type := ∀ {α : Type}, α → α → Form α
def CH_type := L.Sentence
def GCH_type := L.Sentence
end Specs.JointFoundations.FND02
