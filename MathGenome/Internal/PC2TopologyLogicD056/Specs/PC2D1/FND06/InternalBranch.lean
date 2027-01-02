import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.InternalIteration

open JointFoundations.FND02 JointFoundations.FND02.Core
universe u

namespace PC2D1.FND06.InternalBranch.Expected
open InternalIteration

/-- Internal FND06-D01-09b4. Both the branch and any putative descending
sequence of tags are sets in the interpreting universe. -/
def cofinal : Prop :=
  ∀ {M : Type u} [Nonempty M] (E : M → M → Prop), SetTheory.models E Core.ZFC →
    ∀ o, Omega.leastInductive E o → ∀ t, OmegaTree E o t →
      ∃ b, Cofinal E o t b ∧ ¬ Bad E o t b

end PC2D1.FND06.InternalBranch.Expected
