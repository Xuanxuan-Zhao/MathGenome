import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.C05_02

namespace PC2D1.FND05.C05_07.Expected
open Lightface SequenceTrees KBOrder C05_02

def gandyBasis : Prop :=
  ∀ A : Set Baire, A.Nonempty → Sigma11 none (reals A) →
    ∃ x ∈ A, omegaOne (some (graph x)) = churchKleene

def gandyBasisRelative : Prop :=
  ∀ (z : Base) (A : Set Baire), A.Nonempty → Sigma11 z (reals A) →
    ∃ x ∈ A, omegaOne (some (Oracle.join (oracle z) (graph x))) = omegaOne z

end PC2D1.FND05.C05_07.Expected
