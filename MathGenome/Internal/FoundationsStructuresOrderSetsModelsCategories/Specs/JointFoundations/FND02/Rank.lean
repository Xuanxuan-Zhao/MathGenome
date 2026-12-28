import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.C01_03
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.OrdinalOrder

universe w
namespace JointFoundations.FND02.Core.Rank
open ClassRec Recursion

def universeDom : Dom 0 := ⊤
def membership : Rel 0 := mem (some none) none

variable {M : Type w} (E : M → M → Prop)

/-- Membership in the union of the successors of the graph's values,
with empty output if any value fails the ordinal test. -/
def step (g y : M) := ∀ t, E t y ↔
  (∀ i z, graphValue E g i z → isOrdSet E z) ∧
  ∃ i z, graphValue E g i z ∧ (E t z ∨ t = z)

def ranks (F : M → M → Prop) :=
  (∀ x, ∃! y, F x y) ∧
  ∀ x y, F x y → isOrdSet E y ∧
    (∀ t, E t y ↔ ∃ i, E i x ∧ ∃ z, F i z ∧ (E t z ∨ t = z)) ∧
    (Omega.voidSet E x → Omega.voidSet E y) ∧
    ∀ b, isOrdSet E b → (setIncl E y b ↔ ∀ i, E i x → ∀ z, F i z → E z b)
end JointFoundations.FND02.Core.Rank

open JointFoundations.FND02.Core JointFoundations.FND02.Core.Rank
open JointFoundations.FND02.Core.ClassRec JointFoundations.FND02.Core.Recursion
namespace Specs.JointFoundations.FND02

def rankRecursion_type : Prop :=
  ∃ (p : Rule 0) (q : Rel 0), ∀ {M : Type w} [Nonempty M] (E : M → M → Prop),
    modelsZF E → ∀ v : Fin 0 → M,
    (∀ x g y, ruleValue E p v x g y ↔ step E g y) ∧
    (∀ x g, (∃! y, ruleValue E p v x g y) ∧
      ∀ y, ruleValue E p v x g y → isOrdSet E y) ∧
    ranks E (instanceRel E q v) ∧
    (∀ a, transSet E a → ∃! f, localSolution E universeDom membership v p a f) ∧
    (∀ a f, localSolution E universeDom membership v p a f →
      ∀ x, E x a → ∀ y, graphValue E f x y ↔ instanceRel E q v x y) ∧
    ∀ {l} (s : Rel l) (u : Fin l → M), solves E universeDom membership v p (instanceRel E s u) →
      ∀ x y, instanceRel E s u x y ↔ instanceRel E q v x y

end Specs.JointFoundations.FND02
