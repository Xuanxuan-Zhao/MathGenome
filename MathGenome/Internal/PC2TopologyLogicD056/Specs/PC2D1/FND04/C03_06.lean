import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.ProofCheck

namespace PC2D1.FND04.C03_06
open Arithmetic HilbertSyntax ProofCheck

def Expected.rosser : Prop :=
  ∀ (P : List ℕ) (S : Presentation),
    let T := certified P S.toFlags (tester S.E)
    (∀ a ∈ Q P, Proves T a) →
    (∀ a : Sentence (lang P), Proves T a → ¬ Derives T a.val.neg) →
    ∃ R : Sentence (lang P), ¬ Proves T R ∧ ¬ Derives T R.val.neg

end PC2D1.FND04.C03_06
