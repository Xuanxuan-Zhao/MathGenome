import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.C03_01
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.HierarchyZF
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.CanonicalOrder
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.C04_01

universe w
open JointFoundations.FND02 JointFoundations.FND02.Core
open JointFoundations.FND02.Core.Constructible JointFoundations.FND02.Core.Absolute
open JointFoundations.FND02.Core.Canonical JointFoundations.FND02.Core.Omega
open JointFoundations.FND02.Core.Truth JointFoundations.FND02.Codes

namespace Specs.JointFoundations.FND02

def relativeInner_type : Prop :=
  ∃ (P : Programs) (q c : Form (Fin 3)),
  ∀ {M : Type w} [Nonempty M] (E : M → M → Prop), modelsZF E →
    (∀ o, leastInductive E o → ∃ D : Machine E o, D.Laws ∧ D.represents P ∧ D.codeSets) ∧
    (∀ (S : Set M) [Nonempty S], innerModel E ZF S → Agreement E S P) ∧
    ∀ a,
    let B := fun t => {x | ∃ i m, level E P true false t i m ∧ E x m}
    let F := level E P false true a
    let K := {x | ∃ i m, F i m ∧ E x m}
    (innerModel E ZF (B a) ∧ a ∈ B a ∧
      ∀ S, innerModel E ZF S → a ∈ S → B a ⊆ S) ∧
    innerModel E ZFC K ∧ Laws E P true a q c ∧
    (∀ i m, F i m → ∀ j d, nextSet E i j → F j d →
      ∃ s, E s d ∧ (∀ x, E x s ↔ E x a ∧ E x m) ∧
      ∀ [Nonempty K], ∃ t k n r : K, t.val = s ∧ k.val = i ∧ n.val = m ∧
        level (sub E K) P false true t k n ∧ At (sub E K) true t q k r ∧
        At E true a q i r.val ∧ wellOrdersSet (sub E K) n r) ∧
    (∃ t ∈ K, (∀ x, E x t ↔ E x a ∧ x ∈ K) ∧
      (∀ i m, level E P false true t i m ↔ F i m) ∧ K = B t) ∧
    ((∀ x, E x a → isOrdSet E x) → a ∈ K ∧ B a = K)

end Specs.JointFoundations.FND02
