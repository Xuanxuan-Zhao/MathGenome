import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.C03_08

namespace PC2D1.FND04.PresentationDependence
open Arithmetic HilbertSyntax SyntaxCodes ProofCheck PABase Graph C03_03 CertificateRules

def flags : Flags := ⟨true,some .arithmetic⟩
def pres (e : PRScheme 2) : Presentation := ⟨flags,e⟩
def axioms (e : PRScheme 2) := certified [] flags (tester e)
def absurdity : F := .equal zero (succ zero)
def b := form absurdity
def consistency (d : Code) := (box d absurdity).neg

def fixedChecker (G : Family) (c : Parts) (e : PRScheme 2) (d : Code) :=
  Verified [] (pres e) d ∧ d.graph = G (V c e) ∧ Extra [] d (G e)

-- Slots 2 and 1 are the conclusion and proof respectively.
def translation (s p : Code) : F := .all 1 (s.chk.imp p.thm)
def obstruction (s p : Code) (T : Theory (lang [])) :=
  ¬ Derives T ((box s absurdity).imp (box p absurdity)) ∧
  ¬ Derives T ((translation s p).inst 2 (numeral b)) ∧
  ¬ Derives T ((translation s p).all 2)

def expected : Prop :=
  ∃ (G : Family) (c : Parts) (p : Code) (u : PRScheme 2) (du : Code)
    (s : PRScheme 2) (ds : Code),
    Equations G ∧ Eliminates G ∧ ProofCheck.Correct [] flags c ∧
    fixedChecker G c .zero p ∧ fixedChecker G c u du ∧ fixedChecker G c s ds ∧
    (∀ a e, tester u a e = 1 ↔ a = form (consistency p) ∧ e = 0) ∧
    (∀ a e, tester s a e = (if a = b then tester (V c u) e b else 0)) ∧
    axioms .zero = PA ∧
    (∀ a : F, Derives (axioms s) a ↔ Derives (axioms .zero) a) ∧
    Derives PA ((box du absurdity).imp (box ds absurdity)) ∧
    obstruction ds p (axioms .zero) ∧ obstruction ds p (axioms s)

end PC2D1.FND04.PresentationDependence
