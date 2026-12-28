import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.MeasureCondensation
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.SuccessorCardinal

universe w
open JointFoundations.FND02 JointFoundations.FND02.Core
open JointFoundations.FND02.Core.Omega JointFoundations.FND02.Core.Truth
open JointFoundations.FND02.Core.Constructible JointFoundations.FND02.Codes
namespace Specs.JointFoundations.FND02

def measureGCHAbove_type : Prop :=
  ∃ P : Programs, ∀ {M : Type w} [Nonempty M] (E : M → M → Prop), modelsZF E →
    (∀ o, leastInductive E o → ∃ D : Machine E o, D.Laws ∧ D.represents P ∧ D.codeSets) ∧
    (satisfies E choiceAx default → ∀ k U, normalMeasure E k U →
      (∀ x, ∃ i m, level E P false true U i m ∧ E x m) →
      ∀ o l s, leastInductive E o → isSuccessorCardinal E l s →
        setIncl E o l → setIncl E k l →
        (∀ x, setIncl E x l → ∃ i m, E i s ∧ level E P false true U i m ∧ E x m) ∧
        ∀ p, (∀ x, E x p ↔ setIncl E x l) → sameSize E p s)

end Specs.JointFoundations.FND02
