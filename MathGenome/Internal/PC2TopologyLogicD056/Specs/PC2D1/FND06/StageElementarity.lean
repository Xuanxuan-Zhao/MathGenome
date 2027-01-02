import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.InternalEvaluation

open JointFoundations.FND02 JointFoundations.FND02.Core
universe u
namespace PC2D1.FND06.StageElementarity
open InternalIteration InternalEvaluation
variable {M : Type u} (E : M → M → Prop)

def Elementary (o t i j : M) :=
  let S : Set M := Domain E o t i
  let T : Set M := Domain E o t j
  ∃ (s : S.Nonempty) (w : T.Nonempty) (f : S → T),
    (∀ x y, Map E o t i j x.val y.val ↔ f x = y) ∧
    SetTheory.elementary (stage E S s).r (stage E T w).r f

namespace Expected
def result : Prop :=
  ∀ {V : Type u} [Nonempty V] (E : V → V → Prop), SetTheory.models E Core.ZFC →
  ∀ o, Omega.leastInductive E o →
  ∀ (δ : TupleForm 4) (φ μ : TupleForm 6), InternalEvaluation.Uniform E δ φ μ →
  ∀ t d, Le E d o → Nice E o t d →
  (∀ i, Node E o t i → Evaluated E o t i) →
  (∀ i, Node E o t i → SetTheory.transitiveModel E (Domain E o t i) Core.ZFC) →
  (∀ b j, Node E o t j → Link E t b j → Ancestor E o t b j ∧ Elementary E o t b j) →
  ∀ i j, Ancestor E o t i j → Elementary E o t i j
end Expected
end PC2D1.FND06.StageElementarity
