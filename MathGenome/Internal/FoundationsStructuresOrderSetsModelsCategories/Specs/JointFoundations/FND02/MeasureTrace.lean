import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.RelativeInner
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.Measures

universe w
open JointFoundations.FND02 JointFoundations.FND02.Core
open JointFoundations.FND02.Core.Constructible JointFoundations.FND02.Core.Absolute
open JointFoundations.FND02.Core.Canonical JointFoundations.FND02.Core.Omega
open JointFoundations.FND02.Core.Truth JointFoundations.FND02.Codes

namespace Specs.JointFoundations.FND02

def measureTrace_type : Prop :=
  ∃ (P : Programs) (q c : Form (Fin 3)),
  ∀ {M : Type w} [Nonempty M] (E : M → M → Prop), modelsZF E →
    (∀ o, leastInductive E o → ∃ D : Machine E o, D.Laws ∧ D.represents P ∧ D.codeSets) ∧
    ∀ κ U, normalMeasure E κ U →
    let F := level E P false true U
    let K := {x | ∃ i m, F i m ∧ E x m}
    innerModel E ZFC K ∧ Laws E P true U q c ∧
    ∃ k t : K, k.val = κ ∧ (∀ x, E x t.val ↔ E x U ∧ x ∈ K) ∧
    ∀ [Nonempty K],
    let I := sub E K
    normalMeasure I k t ∧ Laws I P true t q c ∧
    (∀ x : K, ∃ i m, level I P false true t i m ∧ I x m) ∧
    (∀ i m : K, level I P false true t i m ↔ F i.val m.val) ∧
    ∀ i, isOrdSet E i → ∃ j m r : K, j.val = i ∧
      F i m.val ∧ level I P false true t j m ∧
      At E true U q i r.val ∧ At I true t q j r

end Specs.JointFoundations.FND02
