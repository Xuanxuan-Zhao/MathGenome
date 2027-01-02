import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.Enumeration
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.FiniteDioph

namespace PC2D1.FND05.DPRM

def representation : Prop :=
  ∀ {n : ℕ} (R : (Fin n → ℕ) → Prop),
    Enumeration.CERelation R ↔ FiniteDioph {x | R x}

end PC2D1.FND05.DPRM
