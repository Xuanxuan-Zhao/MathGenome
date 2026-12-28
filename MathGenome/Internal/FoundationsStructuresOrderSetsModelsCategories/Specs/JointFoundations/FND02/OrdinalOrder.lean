import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.OrdinalDefs
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.Graphs

universe w
namespace JointFoundations.FND02.Core
variable {M : Type w} (E : M → M → Prop)

def setIncl (a b : M) := ∀ x, E x a → E x b
def transSet (a : M) := ∀ x, E x a → setIncl E x a
def memWellOrder (a : M) :=
  (∀ b, setIncl E b a → (∃ x, E x b) → ∃ x, E x b ∧ ∀ y, E y b → ¬ E y x) ∧
  (∀ x, E x a → ¬ E x x) ∧
  (∀ x, E x a → ∀ y, E y a → x = y ∨ E x y ∨ E y x) ∧
  (∀ x, E x a → ∀ y, E y a → ∀ z, E z a → E x y ∧ E y z → E x z)

def isOrdSet (a : M) := transSet E a ∧ memWellOrder E a
def properInitial (i a : M) :=
  setIncl E i a ∧ i ≠ a ∧ ∀ x, E x i → ∀ y, E y a → E y x → E y i

def boundedOrdinal {α : Type} (a : α) : Form α :=
  membershipTransitive a ⊓ ball a (membershipTransitive none)
end JointFoundations.FND02.Core

open JointFoundations.FND02 JointFoundations.FND02.Core
namespace Specs.JointFoundations.FND02

def ordinalRealize_type : Prop := ∀ {M : Type w} [Nonempty M] (E : M → M → Prop)
    {α : Type} (s : α → M) (a : α),
  (satisfies E (strictWellOrderOn a memRel) s ↔ memWellOrder E (s a)) ∧
  (satisfies E (ordinal a) s ↔ isOrdSet E (s a)) ∧
  (satisfies E (boundedOrdinal a) s ↔
    transSet E (s a) ∧ ∀ x, E x (s a) → transSet E x)

def ordinalSegments_type : Prop := ∀ {M : Type w} [Nonempty M] (E : M → M → Prop)
    (_ : modelsZF E) (a i : M), isOrdSet E a →
  (E i a ↔ properInitial E i a) ∧ (E i a → isOrdSet E i)

def ordinalComparison_type : Prop := ∀ {M : Type w} [Nonempty M] (E : M → M → Prop)
    (_ : modelsZF E) (a b : M), isOrdSet E a → isOrdSet E b →
  (E a b ∨ a = b ∨ E b a) ∧ (E a b → a ≠ b ∧ ¬ E b a) ∧
  (E b a → a ≠ b) ∧ (setIncl E a b ↔ E a b ∨ a = b) ∧
  (E a b ↔ setIncl E a b ∧ a ≠ b)

def ordinalFamily_type : Prop := ∀ {M : Type w} [Nonempty M] (E : M → M → Prop)
    (_ : modelsZF E) (a : M), (∀ x, E x a → isOrdSet E x) →
  memWellOrder E a ∧ ∃ u, (∀ t, E t u ↔ ∃ x, E x a ∧ E t x) ∧
    isOrdSet E u ∧ (∀ x, E x a → E x u ∨ x = u) ∧
    (∀ b, isOrdSet E b → (∀ x, E x a → E x b ∨ x = b) → E u b ∨ u = b) ∧
    ((∀ x, ¬ E x a) → u = a ∧ ∀ x, ¬ E x u)

def ordinalBoundedTest_type : Prop := ∀ {M : Type w} [Nonempty M] (E : M → M → Prop)
    (_ : modelsZF E) {α : Type} (s : α → M) (a : α),
  satisfies E (ordinal a) s ↔ satisfies E (boundedOrdinal a) s

end Specs.JointFoundations.FND02
