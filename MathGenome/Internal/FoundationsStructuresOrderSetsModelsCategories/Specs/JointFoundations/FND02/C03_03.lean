import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.SuccessorRegularity

universe w
open JointFoundations.FND02 JointFoundations.FND02.Core
open JointFoundations.FND02.Core.Recursion
namespace Specs.JointFoundations.FND02

def cofinalityFacts_type : Prop :=
  cofinalSequences_type.{w} ∧ successorRegularity_type.{w} ∧ hartogsSuccessor_type.{w} ∧
  ∀ {M : Type w} [Nonempty M] (E : M → M → Prop), modelsZF E →
  satisfies E choiceAx default → ∀ {α : Type} (s : α → M) (k : α),
  satisfies E (infiniteCardinal k) s →
  (satisfies E (regularCardinal k) s ↔ isCofinality E (s k) (s k)) ∧
  (satisfies E (singularCardinal k) s ↔ ¬ isCofinality E (s k) (s k))

def alephEnumeration_type : Prop :=
  ∃ q : ClassRec.Rel 0, ∀ {M : Type w} [Nonempty M] (E : M → M → Prop), modelsZF E →
  satisfies E choiceAx default →
  let A := instanceRel E q Fin.elim0
  (∀ i, isOrdSet E i → ∃! k, A i k) ∧
  (∀ i k, A i k → isOrdSet E i ∧ isInitial E k ∧
    ∃ o, Omega.leastInductive E o ∧ setIncl E o k) ∧
  (∀ k o, isInitial E k → Omega.leastInductive E o → setIncl E o k → ∃! i, A i k) ∧
  (∀ i j k l, A i k → A j l → E i j → E k l) ∧
  (∀ i j k l, A i k → A j l → Omega.nextSet E i j → isSuccessorCardinal E k l) ∧
  (∀ i k, A i k → OrdinalRec.limitAt E i →
    isInitial E k ∧ ∀ x, E x k ↔ ∃ j l, E j i ∧ A j l ∧ E x l) ∧
  ∀ o, Omega.leastInductive E o →
    (∃ z u v a b, Omega.voidSet E z ∧ Omega.nextSet E z u ∧ Omega.nextSet E u v ∧
      A z o ∧ A u a ∧ A v b ∧ isSuccessorCardinal E o a ∧ isSuccessorCardinal E a b) ∧
    ∀ k, A o k → isCofinality E k o ∧
      ∃ f, increasingCofinal E k o f ∧ ∀ i l, graphValue E f i l ↔ E i o ∧ A i l

end Specs.JointFoundations.FND02
