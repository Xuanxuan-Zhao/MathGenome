import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.C03_07
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.Diagonal

namespace PC2D1.FND04.C03_08
open Arithmetic HilbertSyntax SyntaxCodes ProofCheck C03_03 CertificateRules

/-- Read the same arithmetic syntax code in the expanded signature. -/
def boxed {P : List Nat} (d : Code) (a : Fm P) : Fm P :=
  (parse P (form (box d a))).2

def expected : Prop :=
  ∀ (P : List Nat) (s : Presentation) (d : Code), Verified P s d → containsPA s →
  let T := certified P s.toFlags (tester s.E)
  (∀ a : Sentence (lang P),
    Derives T ((boxed d ((boxed d a.val).imp a.val)).imp (boxed d a.val)) ∧
    (Derives T ((boxed d a.val).imp a.val) → Proves T a)) ∧
  ((∀ b : Sentence (lang P), Proves T b → ¬ Derives T b.val.neg) →
    ¬ Derives T (boxed d (.equal zero (succ zero))).neg)

end PC2D1.FND04.C03_08
