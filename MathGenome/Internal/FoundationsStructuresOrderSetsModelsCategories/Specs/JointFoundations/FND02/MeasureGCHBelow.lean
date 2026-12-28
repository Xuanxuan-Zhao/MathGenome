import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.MeasureCondensation
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.SuccessorRegularity

universe w
open JointFoundations.FND02 JointFoundations.FND02.Core
open JointFoundations.FND02.Core.Constructible JointFoundations.FND02.Core.Truth
open JointFoundations.FND02.Codes

namespace Specs.JointFoundations.FND02

/-- A uniform internal syntax for the predicate hierarchy, with the below-measure
    instances of the matrix of GCH in every ZFC universe equal to L[U]. -/
def measureGCHBelow_type : Prop :=
  ∃ P : Programs, ∀ {M : Type w} [Nonempty M] (E : M → M → Prop), modelsZF E →
    (∀ o, Omega.leastInductive E o → ∃ D : Machine E o, D.Laws ∧ D.represents P ∧ D.codeSets) ∧
    (satisfies E choiceAx default → ∀ k U, normalMeasure E k U →
      (∀ x, ∃ i m, level E P false true U i m ∧ E x m) →
      ∀ l, E l k → satisfies E (infiniteCardinal ()) (fun _ => l) →
      ∃ s, isSuccessorCardinal E l s ∧ satisfies E (twoPower 0 1) ![l,s])

end Specs.JointFoundations.FND02
