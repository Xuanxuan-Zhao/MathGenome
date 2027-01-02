import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.ProofCheck
import Mathlib.Computability.RE

namespace PC2D1.FND04.Undecidable.Expected
open Arithmetic HilbertSyntax SyntaxCodes ProofCheck

def essential : Prop :=
  ∀ (P : List ℕ) (T : Theory (lang P)),
    (∀ s ∈ Q P, Proves T s) → ¬ Derives T Formula.falsum →
    ¬ ComputablePred (fun n => ∃ a : Fm P, form a = n ∧ Derives T a)

def incomplete : Prop :=
  ∀ (P : List ℕ) (S : Presentation),
    let T := certified P S.toFlags (tester S.E)
    (∀ s ∈ Q P, Proves T s) → ¬ Derives T Formula.falsum →
    ∃ a : Sentence (lang P), ¬ Proves T a ∧ ¬ Derives T a.val.neg

end PC2D1.FND04.Undecidable.Expected
