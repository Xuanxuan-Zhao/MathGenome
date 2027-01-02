import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.ProofCheck
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.C03_02

namespace PC2D1.FND04.ProofRep
open Arithmetic HilbertSyntax SyntaxCodes ProofCheck PABase PACollect Graph C03_02

/-- Choose the graph family globally and the checker components before
the additional-axiom test is supplied. -/
structure Data where
  G : Family
  parts : List Nat → Flags → Parts
  ws : List Nat → Presentation → List Nat
  body : List Nat → Presentation → F

variable (d : Data) (P : List Nat) (S : Presentation)

def checker := V (d.parts P S.toFlags) S.E

/-- Inputs p and a occupy slots 1 and 2. Bind the output and the
least successful bound before testing the output against one. -/
def proof : F :=
  let b := d.body P S
  let w := d.ws P S
  let t := LeastGraph.fresh b w 0
  .ex 0 (.ex t ((LeastGraph.matrix b w 0 t).conj (.equal (v 0) (numeral 1))))

def pr : F := .ex 1 (proof d P S)

def box (A : Sentence (lang P)) : F :=
  (pr d P S).inst 2 (codeNumeral form A.val)

def Good : Prop :=
  Equations d.G ∧ Eliminates d.G ∧
  (∀ {n} (s : PRScheme n), Sigma1 (d.G s) ∧ (∀ i ∈ (d.G s).fv, i ≤ n) ∧
    (∀ ρ, TrueInNat (d.G s) ρ ↔ ρ 0 = s.eval (args n ρ)) ∧ valid (totalUnique d.G s)) ∧
  (∀ P f, ProofCheck.Correct P f (d.parts P f)) ∧
  ∀ P S, let s := checker d P S
    Delta0 (d.body P S) ∧ d.G s = exBlock (d.ws P S) (d.body P S) ∧
    Decides 2 (fun x => s.eval x = 1) (proof d P S) ∧
    valid (equivalent (proof d P S) ((d.G s).inst 0 (numeral 1))) ∧
    (∀ ρ, TrueInNat (proof d P S) ρ ↔
      ∃ a, form a = ρ 2 ∧ Tree P S.toFlags (tester S.E) (ρ 1) a) ∧
    Sigma1 (pr d P S) ∧ (∀ i ∈ (pr d P S).fv, i = 2) ∧
    (∀ ρ, TrueInNat (pr d P S) ρ ↔
      ∃ a, form a = ρ 2 ∧ Derives (certified P S.toFlags (tester S.E)) a) ∧
    ∀ A : Sentence (lang P), (box d P S A).fv = ∅ ∧
      ∀ ρ, TrueInNat (box d P S A) ρ ↔ Derives (certified P S.toFlags (tester S.E)) A.val

namespace Expected
def checkerType := Data → List Nat → Presentation → PRScheme 2
def proofType := Data → List Nat → Presentation → F
def prType := proofType
def boxType := Data → (P : List Nat) → Presentation → Sentence (lang P) → F
def existence : Prop := ∃ d, Good d
end Expected
end PC2D1.FND04.ProofRep
