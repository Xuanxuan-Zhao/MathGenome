import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.MeasurableSize
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.C01_04
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.C01_05
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.C01_02

universe w
open JointFoundations.FND02 JointFoundations.FND02.Core
open JointFoundations.FND02.Core.Truth JointFoundations.FND02.Core.Collapse
open JointFoundations.FND02.Codes
namespace Specs.JointFoundations.FND02

/-- Only transitivity of the ambient rank segment is needed. -/
def collapseMeasure_type : Prop :=
  ∀ {M : Type w} [Nonempty M] (E : M → M → Prop), modelsZF E →
  satisfies E choiceAx default →
  ∀ o, Omega.leastInductive E o → ∀ (D : Machine E o) (P : Programs),
  D.Laws → D.represents P →
  ∀ k U Y e A r, normalMeasure E k U → transSet E A → E k Y → E U Y →
  (∀ x y, E x Y → E y Y → (graphValue E e x y ↔ E x y)) →
  (∀ x y, E x A → E y A → (graphValue E r x y ↔ E x y)) →
  satisfies E (inclusion P false 0 1 2 3 4 5) ![Y,e,Y,A,r,A] →
  (setIncl E k Y ∨ ∃ s, E s U ∧ ∀ x, E x s ↔ E x Y ∧ E x k) →
  Recursion.minimalProperty E Y e ∧
  extensional (fun x => E x Y) (graphValue E e) ∧
  ∃ B f, setIso E Y e B f ∧
    equation E (fun x => E x Y) (graphValue E e) (graphValue E f) ∧
    graphValue E f k k ∧
    (∃ u, graphValue E f U u ∧ ∀ x, E x u ↔ E x U ∧ E x B) ∧
    (setIncl E k Y → ∀ C, E C Y → setIncl E C k → graphValue E f C C) ∧
    ∃ b, E b U ∧ ∀ x, E x b ↔ E x Y ∧ E x k ∧ graphValue E f x x

end Specs.JointFoundations.FND02
