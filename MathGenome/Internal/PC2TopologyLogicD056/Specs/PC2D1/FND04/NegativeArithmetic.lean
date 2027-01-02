import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.C06_05
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.HAEquality

namespace PC2D1.FND04.NegativeArithmetic.Expected
open HA Negative

def comparison : Prop := ∀ {P : List Nat} (Γ : Set (Form P)) (C : Form P),
  derives true Γ C ↔ derives false (translate '' Γ) (translate C)

def negativeEquiv : Prop := ∀ (A : Form []), HA.Negative A →
  HA.HA ∅ (A.imp (translate A)) ∧ HA.HA ∅ ((translate A).imp A)

def negativeXEquiv : Prop := ∀ (A : Form [1]), NegativeX A →
  HAX ∅ (A.imp (translate A)) ∧ HAX ∅ ((translate A).imp A)

end PC2D1.FND04.NegativeArithmetic.Expected
