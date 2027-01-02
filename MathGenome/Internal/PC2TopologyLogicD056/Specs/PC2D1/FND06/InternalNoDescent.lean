import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.InternalIteration

open JointFoundations.FND02 JointFoundations.FND02.Core
universe u

namespace PC2D1.FND06.InternalNoDescent.Expected
open InternalIteration

/-- No ordinal labelling decreases on every strict ancestry pair. -/
def noDescent : Prop :=
  ∀ {V : Type u} [Nonempty V] (E : V → V → Prop), SetTheory.models E Core.ZFC →
    ∀ o, Omega.leastInductive E o → ∀ t, OmegaTree E o t → ¬ Descent E o t

end PC2D1.FND06.InternalNoDescent.Expected
