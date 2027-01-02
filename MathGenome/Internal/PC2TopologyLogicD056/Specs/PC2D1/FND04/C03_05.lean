import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.Undecidable
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.ProofRep

namespace PC2D1.FND04.C03_05
open Arithmetic HilbertSyntax SyntaxCodes ProofCheck ProofRep

def OmegaConsistent {P : List ℕ} (T : Theory (lang P)) : Prop :=
  ∀ (x : ℕ) (B : Fm P), (∀ i ∈ B.fv, i = x) →
    Derives T (.ex x B) → (∀ n, Derives T (B.inst x (numeral n)).neg) → False

namespace Expected

/-- The same syntax code identifies the pure sentence G and its copy A
in the finite expansion. The equivalence is proved in pure Q. -/
def first : Prop :=
  ∀ (P : List ℕ) (S : Presentation),
    let T := certified P S.toFlags (tester S.E)
    (∀ s ∈ Q P, Proves T s) → ¬ Derives T Formula.falsum →
    ∀ d : Data, Good d →
    ∃ (G : Sentence (lang [])) (A : Sentence (lang P)),
      form A.val = form G.val ∧
      (let C := (pr d P S).neg.inst 2 (numeral (form G.val))
       Derives (Q []) ((G.val.imp C).conj (C.imp G.val))) ∧
      (∀ ρ, TrueInNat G.val ρ) ∧ ¬ Proves T A ∧
      (OmegaConsistent T → ¬ Derives T A.val.neg)

def registerUndecidable : Prop :=
  ∀ (P : List ℕ) (T : Theory (lang P)),
    (∀ s ∈ Q P, Proves T s) → ¬ Derives T Formula.falsum →
    ∀ b : Machine.Program, ¬ ∀ s : Sentence (lang P),
      ∃ y, Machine.Seen b (Machine.single (form s.val)) true y ∧ (Proves T s ↔ 1 = y)

def result : Prop :=
  registerUndecidable ∧
  Undecidable.Expected.essential ∧ Undecidable.Expected.incomplete ∧
    (∃ d : Data, Good d) ∧ first

end Expected
end PC2D1.FND04.C03_05
