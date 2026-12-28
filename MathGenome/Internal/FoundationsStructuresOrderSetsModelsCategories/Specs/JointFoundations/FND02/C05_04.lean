import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.CanonicalOrder
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.C05_03
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.C04_01
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.C03_01

universe w
open JointFoundations.FND02 JointFoundations.FND02.Core
open JointFoundations.FND02.Core.Truth JointFoundations.FND02.Core.Constructible
open JointFoundations.FND02.Core.Canonical JointFoundations.FND02.Core.Absolute
open JointFoundations.FND02.Codes

namespace Specs.JointFoundations.FND02

/-- With the predicate flag off, At evaluates c at (x,x,y), using no
set parameter. Laws includes the well-orders of the levels, initial
segment extension, and agreement of the class relation on each level. -/
def constructibleChoice_type : Prop :=
  ∃ (P : Programs) (q c : Form (Fin 3)),
    ∀ {M : Type w} [Nonempty M] (E : M → M → Prop), modelsZF E →
    (∃ o, Omega.leastInductive E o ∧ ∃ D : Machine E o,
      D.Laws ∧ D.represents P ∧ D.codeSets) ∧
    let K := {x : M | satisfies E (inL P ()) (fun _ => x)}
    innerModel E ZF K ∧ Nonempty K ∧ inside E K choiceAx default ∧
    ∀ [Nonempty K] (a : K),
      let I := sub E K
      Laws E P false a.val q c ∧ Laws I P false a q c ∧
      (∀ x : K, ∃ i m, level I P false false a i m ∧ I x m) ∧
      (∀ x y : K, At I false a c x y ↔ At E false a.val c x.val y.val) ∧
      ∀ A : K, ∃ r : K, wellOrdersSet I A r ∧
        ∀ x y : K, graphValue I r x y ↔ I x A ∧ I y A ∧ At I false a c x y

end Specs.JointFoundations.FND02
