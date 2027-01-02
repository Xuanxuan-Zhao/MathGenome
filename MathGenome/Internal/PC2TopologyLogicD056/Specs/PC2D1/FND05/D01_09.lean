import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.Enumeration
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.Oracle

namespace PC2D1.FND05.D01_09
open Enumeration Oracle

def expectedDensity : Prop :=
  ∀ D C, CE D → CE C → turingLE D C → ¬ turingLE C D →
    ∃ E, CE E ∧ (turingLE D E ∧ ¬ turingLE E D) ∧ (turingLE E C ∧ ¬ turingLE C E)

end PC2D1.FND05.D01_09
