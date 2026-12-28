import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.CardinalComparison

universe w
namespace JointFoundations.FND02.Core
variable {M : Type w} (E : M → M → Prop)

def isCofinalIn (a s : M) := isOrdSet E a ∧ setIncl E s a ∧
  ∀ x, E x a → ∃ y, E y s ∧ (E x y ∨ x = y)

def hasCofinalSize (a k : M) := ∃ s, isCofinalIn E a s ∧ isCardOf E s k

def isCofinality (a k : M) := hasCofinalSize E a k ∧
  ∀ t, E t k → ¬ hasCofinalSize E a t

def increasingCofinal (a k f : M) := graphOn E f k ∧
  (∃ s, isRange E f s ∧ isCofinalIn E a s) ∧
  ∀ i j x y, E i j → graphValue E f i x → graphValue E f j y → E x y

end JointFoundations.FND02.Core

open JointFoundations.FND02 JointFoundations.FND02.Core
namespace Specs.JointFoundations.FND02

def cofinalRealize_type : Prop := ∀ {M : Type w} [Nonempty M] (E : M → M → Prop)
    {α : Type} (s : α → M) (a k : α),
  (satisfies E (cofinalSubset a k) s ↔ isCofinalIn E (s a) (s k)) ∧
  (satisfies E (cofinality a k) s ↔ isCofinality E (s a) (s k)) ∧
  (satisfies E (regularCardinal k) s ↔
    satisfies E (infiniteCardinal k) s ∧ isCofinality E (s k) (s k))

def cofinalSequences_type : Prop := ∀ {M : Type w} [Nonempty M] (E : M → M → Prop),
  modelsZF E → satisfies E choiceAx default → ∀ a, isOrdSet E a →
  (∃! k, isCofinality E a k) ∧
  ∀ k, isCofinality E a k →
    isInitial E k ∧
    (Omega.voidSet E a → k = a) ∧
    (∀ b, Omega.nextSet E b a → ∃ z, Omega.voidSet E z ∧ Omega.nextSet E z k) ∧
    (OrdinalRec.limitAt E a →
      (∃ o, Omega.leastInductive E o ∧ setIncl E o k) ∧
      isCofinality E k k ∧ ∃ f, increasingCofinal E a k f) ∧
    ∀ l, isOrdSet E l → (setIncl E l k ↔
      ∀ s t, setIncl E s a → isCardOf E s t → E t l → ∃ b, E b a ∧ setIncl E s b)

end Specs.JointFoundations.FND02
