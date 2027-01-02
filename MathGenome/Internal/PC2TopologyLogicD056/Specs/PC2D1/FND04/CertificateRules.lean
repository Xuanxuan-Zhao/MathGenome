import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.C03_03

namespace PC2D1.FND04.CertificateRules
open Arithmetic HilbertSyntax SyntaxCodes ProofCheck PABase PACollect Graph PARecCodes PAInst C03_03

variable {P : List Nat} {n : Nat}

def box (d : Code) (a : Fm P) : F := d.thm.inst 2 (numeral (form a))

/-- Slot 0 holds the current code. Slots 1 and 2 hold the numeral code and
the next formula code. The tuple of arithmetic inputs starts at slot 3. -/
def run (d : Code) : List (Nat × Fin n) → F
  | [] => d.thm.inst 2 (v 0)
  | (i,j) :: xs => .ex 1 ((FiniteRecords.at1 d.syntaxOps.num (v (j.val+3)) (v 1)).conj
      (.ex 2 ((d.syntaxOps.put (numeral i) (v 1) (v 0) (v 2)).conj
        ((run d xs).inst 0 (v 2)))))

def bracket (d : Code) (xs : List (Nat × Fin n)) (t : Fin n → T) (a : Fm P) : F :=
  (run d xs).subst fun
    | 0 => numeral (form a)
    | 1 | 2 => zero
    | j+3 => if h : j < n then t ⟨j,h⟩ else zero

def chain (as : List (Fm P)) (b : Fm P) := as.foldr Formula.imp b

def containsPA (s : Presentation) :=
  s.base = true ∧ ∃ scope, s.induction = some scope

def expected : Prop :=
  ∀ (P : List Nat) (s : Presentation) (d : Code), Verified P s d → containsPA s →
  (∀ (n : Nat) (xs : List (Nat × Fin n)), (xs.map Prod.fst).Nodup →
    ∀ (as : List (Fm P)) (b : Fm P),
    Derives (peano P .arithmetic) (allBlock (xs.map Prod.fst) (chain as b)) →
    ∀ t : Fin n → T, valid ((finiteAnd (as.map (bracket d xs t))).imp (bracket d xs t b))) ∧
  (∀ a : Sentence (lang P), Proves (certified P s.toFlags (tester s.E)) a →
    Derives PA (box d a.val)) ∧
  ∀ a b : Sentence (lang P), Derives PA
    ((box d (a.val.imp b.val)).imp ((box d a.val).imp (box d b.val)))
end PC2D1.FND04.CertificateRules
