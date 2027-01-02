import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.Oracle
import Mathlib.Computability.Partrec

namespace PC2D1.FND05.D01_04.Expected
open Oracle

def martinDomination : Prop :=
  ∀ A : Set ℕ, turingLE (iterJump ∅ 2) (jump A) ↔
    ∃ d : ℕ → ℕ, functionReducible d A ∧
      ∀ f : ℕ → ℕ, Computable f → ∃ N, ∀ n ≥ N, f n < d n

end PC2D1.FND05.D01_04.Expected
