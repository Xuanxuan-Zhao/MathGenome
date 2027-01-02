import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.Omniscience
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.BinaryLanguage

namespace PC2D1.FND04.D01_06.Expected
open BinaryTheory Omniscience BinaryLanguage

def comparison : Prop :=
  HA_bin ∅ (.conj (.imp LPO (.conj WLPO MP)) (.imp (.conj WLPO MP) LPO))

def lesser : Prop := HA_bin ∅ (.imp WLPO LLPO)

def uniformMP : Prop := ∃ e : Nat, ∀ ρ : Env, realizes ρ e MP

end PC2D1.FND04.D01_06.Expected
