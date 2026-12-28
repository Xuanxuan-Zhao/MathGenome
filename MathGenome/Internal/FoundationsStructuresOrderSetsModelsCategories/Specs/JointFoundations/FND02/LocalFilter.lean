import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.Trees
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.Inaccessible
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.SmallUnions

universe w
namespace JointFoundations.FND02.Core.Local
variable {M : Type w} (E : M → M → Prop)

/-- A field of subsets containing the singletons. Union follows by De Morgan. -/
def algebra (k B : M) :=
  (∀ x, E x B → setIncl E x k) ∧ E k B ∧
  (∀ x, E x k → ∃ s, E s B ∧ ∀ y, E y s ↔ y = x) ∧
  (∀ a, E a B → ∃ c, E c B ∧ ∀ x, E x c ↔ E x k ∧ ¬ E x a) ∧
  ∀ a b, E a B → E b B → ∃ c, E c B ∧ ∀ x, E x c ↔ E x a ∧ E x b

def proper (k B U : M) :=
  setIncl E U B ∧ E k U ∧ (∀ a, E a U → ∃ x, E x a) ∧
  (∀ a b, E a U → E b B → setIncl E a b → E b U) ∧
  ∀ a b, E a U → E b U → ∃ c, E c U ∧ ∀ x, E x c ↔ E x a ∧ E x b

def result (k B U : M) :=
  proper E k B U ∧
  (∀ F, proper E k B F → setIncl E U F → F = U) ∧
  (∀ D, setIncl E D U → (∃ l, isCardOf E D l ∧ E l k) →
    ∃ c, (∀ x, E x c ↔ E x k ∧ ∀ a, E a D → E x a) ∧
      isCardOf E c k ∧ (E c B → E c U)) ∧
  ∀ a, E a U → isCardOf E a k ∧ ∀ l, E l k → ¬ isCardOf E a l

end JointFoundations.FND02.Core.Local

open JointFoundations.FND02 JointFoundations.FND02.Core
namespace Specs.JointFoundations.FND02

def localFilter_type : Prop := ∀ {M : Type w} [Nonempty M] (E : M → M → Prop),
  modelsZF E → satisfies E choiceAx default → ∀ k B,
  satisfies E (stronglyInaccessible ()) (fun _ => k) →
  satisfies E (treeProperty ()) (fun _ => k) →
  Local.algebra E k B → isCardOf E B k → ∃ U, Local.result E k B U

end Specs.JointFoundations.FND02
