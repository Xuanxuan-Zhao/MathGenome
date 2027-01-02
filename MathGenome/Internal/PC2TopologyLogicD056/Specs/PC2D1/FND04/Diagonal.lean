import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.SyntaxCodes

namespace PC2D1.FND04.Diagonal
open Arithmetic SyntaxCodes HilbertSyntax

def diagonalCode (P : List ℕ) (x n : ℕ) : ℕ :=
  if validF P n then SyntaxCodes.subst P (x, term (numeral (P := P) n)) n else 0

namespace Expected

def codeType := List ℕ → ℕ → ℕ → ℕ

def computation : Prop :=
  ∀ P x, Primrec (diagonalCode P x) ∧
    (∀ n, ¬ validF P n → diagonalCode P x n = 0) ∧
    ∀ A : Fm P, diagonalCode P x (form A) = form (A.inst x (numeral (form A)))

def fixedPoint : Prop :=
  ∀ (P : List ℕ) (v : ℕ) (B : Fm P), (∀ i ∈ B.fv, i = v) →
    ∃ L : Sentence (lang P),
      let C := B.inst v (numeral (form L.val))
      Derives (Q P) ((L.val.imp C).conj (C.imp L.val))

end Expected
end PC2D1.FND04.Diagonal
