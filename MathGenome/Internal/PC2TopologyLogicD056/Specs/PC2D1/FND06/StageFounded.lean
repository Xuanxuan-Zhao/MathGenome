import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.InternalEvaluation

open JointFoundations.FND02 JointFoundations.FND02.Core
universe u
namespace PC2D1.FND06.StageFounded
open InternalIteration InternalEvaluation

def Expected.result : Prop :=
  ∀ {V : Type u} [Nonempty V] (E : V → V → Prop), SetTheory.models E Core.ZFC →
    ∀ o, Omega.leastInductive E o → ∀ (S P : Set V) (p k r g : V),
      Legal E S P o k r g → Coding E p k → Coding E p r →
      Complete E (fun _ => True) o p k r g →
      SetTheory.transitiveModel E S {Core.emptySetAx, Core.pairingAx, Core.unionAx} →
      Founded E P p k r g

end PC2D1.FND06.StageFounded
