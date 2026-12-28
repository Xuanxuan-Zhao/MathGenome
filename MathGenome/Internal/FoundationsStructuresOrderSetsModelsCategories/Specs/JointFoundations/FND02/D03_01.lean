import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.HOD
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.RelativeInner

universe w
open JointFoundations.FND02 JointFoundations.FND02.Core
open JointFoundations.FND02.Core.Constructible JointFoundations.FND02.Core.Omega
open JointFoundations.FND02.Core.ClassRec JointFoundations.FND02.Codes

namespace Specs.JointFoundations.FND02

/-- FND02-D03-01. The defining formula and syntax programs are uniform
over ambient ZF models. The flags of level specify base and predicate. -/
def hodAndRelativeConstructibility_type : Prop :=
  ∃ (hod : Dom 0) (Q P : Truth.Programs),
  ∀ {M : Type w} [Nonempty M] (E : M → M → Prop), modelsZF E →
    let W := hereditaryOD E (OD.definedFrom E (isOrdSet E))
    let B := fun a => {x | ∃ i m, level E P true false a i m ∧ E x m}
    let K := fun a => {x | ∃ i m, level E P false true a i m ∧ E x m}
    (∃ o, leastInductive E o ∧
      (∃ D : Machine E o, D.Laws ∧ D.represents Q ∧ D.codeSets) ∧
      (∃ D : Machine E o, D.Laws ∧ D.represents P ∧ D.codeSets)) ∧
    W = classSet E ⟨0,hod,Fin.elim0⟩ ∧ innerModel E ZFC W ∧
    {x | satisfies E (inL Q ()) (fun _ => x)} ⊆ W ∧
    ∀ a, HierarchyLaws E P true false a ∧ HierarchyLaws E P false true a ∧
      innerModel E ZF (B a) ∧ a ∈ B a ∧
      (∀ S, innerModel E ZF S → a ∈ S → B a ⊆ S) ∧
      innerModel E ZFC (K a) ∧
      ((∀ x, E x a → isOrdSet E x) → a ∈ K a ∧ B a = K a) ∧
      ∃ t ∈ K a, (∀ x, E x t ↔ E x a ∧ x ∈ K a) ∧ K a = B t

end Specs.JointFoundations.FND02
