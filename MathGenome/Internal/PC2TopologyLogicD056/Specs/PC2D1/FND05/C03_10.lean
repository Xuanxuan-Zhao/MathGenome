import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.Oracle
import Mathlib.Computability.Partrec

namespace PC2D1.FND05.C03_10.Expected

def minimalNonzeroDegree : Prop :=
  ∃ A : Set ℕ, ¬ Computable (Oracle.characteristic A) ∧
    ∀ B : Set ℕ, Oracle.turingLE B A →
      Computable (Oracle.characteristic B) ∨ Oracle.turingLE A B

end PC2D1.FND05.C03_10.Expected
