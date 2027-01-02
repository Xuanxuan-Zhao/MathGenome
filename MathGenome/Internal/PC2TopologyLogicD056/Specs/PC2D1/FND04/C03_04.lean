import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.Diagonal
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.BoundedTruth

namespace PC2D1.FND04.C03_04.Expected
open Arithmetic HilbertSyntax SyntaxCodes

def diagonal : Prop := Diagonal.Expected.fixedPoint

/-- Even agreement just on sentence codes is impossible. -/
def undefinable : Prop :=
  ∀ (v : ℕ) (B : Fm []), (∀ i ∈ B.fv, i = v) →
    ∀ ρ : ℕ → ℕ, ¬ ∀ L : Sentence (lang []),
      TrueInNat B (Function.update ρ v (form L.val)) ↔ TrueInNat L.val ρ

def bounded : Prop := BoundedTruth.Spec.truth

end PC2D1.FND04.C03_04.Expected
