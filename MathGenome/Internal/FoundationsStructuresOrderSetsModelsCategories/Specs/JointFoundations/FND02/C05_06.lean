import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.C05_05
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.Metatheory

open JointFoundations.FND02 JointFoundations.FND02.Core
open JointFoundations.FND02.Core.Truth JointFoundations.FND02.Core.Constructible
open JointFoundations.FND02.Codes

namespace Specs.JointFoundations.FND02

/-- Fix a uniform implementation of the syntax programs defining L before
assuming consistency. Its correctness holds in every ZF structure. -/
def conConstructible_type : Prop :=
  ∃ P : Programs,
    (∀ {M : Type} [Nonempty M] (E : M → M → Prop), modelsZF E →
      ∃ o, Omega.leastInductive E o ∧ ∃ D : Machine E o,
        D.Laws ∧ D.represents P ∧ D.codeSets) ∧
    (Con ZF → Con (insert (vEqualsL P) (insert GCH ZFC)))

def conCH_type : Prop := Con ZF → Con (insert CH ZFC)

end Specs.JointFoundations.FND02
