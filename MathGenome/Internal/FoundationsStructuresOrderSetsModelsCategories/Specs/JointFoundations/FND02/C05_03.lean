import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.C05_02
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.HierarchyZF

universe w
open JointFoundations.FND02.Core.Truth
open JointFoundations.FND02 JointFoundations.FND02.Core
open JointFoundations.FND02.Core.Constructible JointFoundations.FND02.Codes

namespace Specs.JointFoundations.FND02

/-- A uniform syntax program, the parameter-free union of the levels,
and its interpretation in every inner model, including itself. -/
def leastInnerModel_type : Prop :=
  ∃ P : Programs, ∀ {M : Type w} [Nonempty M] (E : M → M → Prop), modelsZF E →
    (∃ o, Omega.leastInductive E o ∧ ∃ D : Machine E o,
      D.Laws ∧ D.represents P ∧ D.codeSets) ∧
    let K := {x : M | satisfies E (inL P ()) (fun _ => x)}
    (∀ a, K = {x | ∃ i m, level E P false false a i m ∧ E x m}) ∧
    innerModel E ZF K ∧ inside E K (vEqualsL P) default ∧
    ∀ W : Set M, innerModel E ZF W →
      K ⊆ W ∧ ∀ x : W, inside E W (inL P ()) (fun _ => x) ↔ x.val ∈ K

end Specs.JointFoundations.FND02
