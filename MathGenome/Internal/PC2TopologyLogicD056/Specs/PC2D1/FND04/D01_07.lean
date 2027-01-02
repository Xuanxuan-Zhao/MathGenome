import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.Omniscience
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.BinaryLanguage

namespace PC2D1.FND04.D01_07.Expected
open BinaryTheory BinaryLanguage Omniscience

def separation : Prop :=
  (¬ ∃ e : Nat, ∀ ρ : Env, realizes ρ e LLPO) ∧
  (¬ ∃ e : Nat, ∀ ρ : Env, realizes ρ e WLPO) ∧
  (¬ ∃ e : Nat, ∀ ρ : Env, realizes ρ e LPO) ∧
  ¬ HA_bin {MP} .bot ∧
  ¬ HA_bin {MP} LLPO ∧
  ¬ HA_bin {MP} WLPO ∧
  ¬ HA_bin {MP} LPO

end PC2D1.FND04.D01_07.Expected
