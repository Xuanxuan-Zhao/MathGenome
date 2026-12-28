import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.C02_01

universe w
namespace JointFoundations.FND02.Core
open Recursion Collapse
variable {M : Type w} (E : M → M → Prop)

def injectsInto (B A : M) : Prop :=
  ∃ f, graphOn E f B ∧ (∀ x y, graphValue E f x y → E y A) ∧
    ∀ x y z, graphValue E f x z → graphValue E f y z → x = y

def wellOrdersSet (Y r : M) : Prop :=
  (∀ p, E p r → ∃ x, E x Y ∧ ∃ y, E y Y ∧ kuratowski E x y p) ∧
  minimalProperty E Y r ∧
  (∀ x, E x Y → ¬ graphValue E r x x) ∧
  (∀ x, E x Y → ∀ y, E y Y → x = y ∨ graphValue E r x y ∨ graphValue E r y x) ∧
  (∀ x, E x Y → ∀ y, E y Y → ∀ z, E z Y →
    graphValue E r x y → graphValue E r y z → graphValue E r x z)

def subsetOrderType (A B : M) : Prop :=
  isOrdSet E B ∧ ∃ Y r f, setIncl E Y A ∧ wellOrdersSet E Y r ∧ setIso E Y r B f

end JointFoundations.FND02.Core

open JointFoundations.FND02.Core
namespace Specs.JointFoundations.FND02

def hartogs_type : Prop := ∀ {M : Type w} [Nonempty M] (E : M → M → Prop),
  modelsZF E → ∀ A, ∃ h, isOrdSet E h ∧ ¬ injectsInto E h A ∧
    (∀ B, isOrdSet E B → ¬ injectsInto E B A → E h B ∨ h = B) ∧
    (∀ B, E B h ↔ isOrdSet E B ∧ injectsInto E B A) ∧
    (∀ B, E B h ↔ subsetOrderType E A B) ∧
    ((∀ x, ¬ E x A) → ∀ x, E x h ↔ x = A)

end Specs.JointFoundations.FND02
