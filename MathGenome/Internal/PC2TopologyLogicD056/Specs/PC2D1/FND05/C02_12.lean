import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.DPRM
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.PolyCodes

namespace PC2D1.FND05.C02_12
open PolyCodes

/-- Only actual polynomial inputs require a terminating, correct answer. -/
def Solver (S : Code → Prop) : Prop :=
  ∃ d : Code → Part ℕ, Partrec d ∧ ∀ {n} (p : ZExpr (Fin n)),
    (S (pack p) → 1 ∈ d (pack p)) ∧ (¬ S (pack p) → 0 ∈ d (pack p))

namespace Spec
def tenth : Prop := DPRM.representation ∧ ¬ Solver SolN ∧ ¬ Solver SolZ
end Spec
end PC2D1.FND05.C02_12
