import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.HierarchyAbsoluteness

universe w
open JointFoundations.FND02 JointFoundations.FND02.Core
open JointFoundations.FND02.Core.Truth JointFoundations.FND02.Core.Constructible
open JointFoundations.FND02.Core.Absolute JointFoundations.FND02.Codes

namespace Specs.JointFoundations.FND02

/-- The two false flags remove both the starting parameter and the predicate.
The assignment slot a is unused by both formulas. -/
def constructibleLevels_type : Prop :=
  ∃ (P : Programs) (T : Finset L.Sentence), (T : L.Theory) ⊆ ZF ∧
    ∀ {M : Type w} [Nonempty M] (E : M → M → Prop), modelsZF E →
      (∃ o, Omega.leastInductive E o ∧ ∃ D : Machine E o,
        D.Laws ∧ D.represents P ∧ D.codeSets) ∧
      (∀ a, OperationLaws E P false a ∧ HierarchyLaws E P false false a ∧
        ∀ m d, operation E P false a m d ↔
          (Omega.voidSet E m ∧ ∀ x, E x d ↔ x = m) ∨
          (¬ Omega.voidSet E m ∧ satisfies E (collect P false 1 1 2) ![a,m,d])) ∧
      ∀ (S : Set M) [Nonempty S], Down E S → Models (sub E S) T → Agreement E S P

end Specs.JointFoundations.FND02
