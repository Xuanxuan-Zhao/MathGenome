import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.InductionOrders
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.OmegaCalc
import Mathlib.SetTheory.Ordinal.Veblen

namespace PC2D1.FND04.OmegaSingleton.Expected
open Arithmetic HilbertSyntax InductionOrders OmegaCalc Ordinal

def singletonBound : Prop :=
  ∀ (p : Presentation), Proves PAX p.test →
    ∃ α : Ordinal.{0}, α < ε₀ ∧ ∀ n ∈ p.domain,
      Deriv (some ⟨p.domain, p.precedes⟩) 0 α {atomX true n}

end PC2D1.FND04.OmegaSingleton.Expected
