import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.Omega
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.ClosureFormula

universe w
open JointFoundations.FND02.Core JointFoundations.FND02.Core.Omega
namespace Specs.JointFoundations.FND02

def unionIteration_type : Prop := ∀ {M : Type w} [Nonempty M] (E : M → M → Prop),
  modelsZF E → ∀ o, leastInductive E o → ∀ a,
  ∃ f b, graphOn E f o ∧
    (∀ z, voidSet E z → graphValue E f z a) ∧
    (∀ n s x y, E n o → nextSet E n s → graphValue E f n x → graphValue E f s y →
      ∀ t, E t y ↔ ∃ u, E u x ∧ E t u) ∧
    (∀ t, E t b ↔ ∃ n, E n o ∧ ∃ x, graphValue E f n x ∧ E t x) ∧
    transSet E b ∧ incl E a b ∧ (∀ c, transSet E c → incl E a c → incl E b c) ∧
    closureGraph E a b ∧ ∀ c, closureGraph E a c → c = b

def closureExists_type : Prop := ∀ {M : Type w} [Nonempty M] (E : M → M → Prop),
  modelsZF E → ∀ a, ∃! b, closureGraph E a b

def singletonClosure_type : Prop := ∀ {M : Type w} [Nonempty M] (E : M → M → Prop),
  modelsZF E → ∀ a, ∃ s b, (∀ x, E x s ↔ x = a) ∧ closureGraph E s b ∧
    transSet E b ∧ E a b ∧
    ∀ d, incl E d b → (∃ x, E x d) → ∃ x, E x d ∧ ∀ y, E y d → ¬ E y x

end Specs.JointFoundations.FND02
