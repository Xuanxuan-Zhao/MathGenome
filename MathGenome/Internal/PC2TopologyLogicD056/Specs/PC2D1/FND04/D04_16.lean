import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.ModalProof
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.C03_08

namespace PC2D1.FND04.D04_16
open Arithmetic HilbertSyntax ProofCheck C03_03 CertificateRules

def paPresentation : Presentation where
  base := true
  induction := some .arithmetic
  E := .zero

abbrev Interpretation := Modal.Atom → Sentence (lang [])

/-- Boolean constants use reflexivity of zero and its negation. -/
def translate (d : Code) (I : Interpretation) : Modal.Formula → Fm []
  | .atom p => (I p).val
  | .bot => .neg (.equal zero zero)
  | .top => .equal zero zero
  | .neg A => .neg (translate d I A)
  | .conj A B => .conj (translate d I A) (translate d I B)
  | .disj A B => .disj (translate d I A) (translate d I B)
  | .imp A B => .imp (translate d I A) (translate d I B)
  | .iff A B => PACollect.equivalent (translate d I A) (translate d I B)
  | .box A => box d (translate d I A)

def expected : Prop :=
  (∃ d, Verified [] paPresentation d) ∧
  ∀ d, Verified [] paPresentation d → ∀ (I : Interpretation) (A : Modal.Formula),
    (translate d I A).fv = ∅ ∧
    (Modal.TheoremProof Modal.GL A → Derives PA (translate d I A))

end PC2D1.FND04.D04_16
