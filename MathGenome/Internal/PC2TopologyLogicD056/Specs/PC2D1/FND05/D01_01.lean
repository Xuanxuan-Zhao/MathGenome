import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.C03_02
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.StageApprox

namespace PC2D1.FND05.D01_01.Expected
open Oracle

def friedbergMuchnik : Prop :=
  ∃ A B : Set ℕ, Enumeration.CE A ∧ Enumeration.CE B ∧
    ¬ turingLE A B ∧ ¬ turingLE B A ∧
    (turingLE ∅ A ∧ ¬ turingLE A ∅) ∧ (turingLE A K ∧ ¬ turingLE K A) ∧
    (turingLE ∅ B ∧ ¬ turingLE B ∅) ∧ (turingLE B K ∧ ¬ turingLE K B)

end PC2D1.FND05.D01_01.Expected
