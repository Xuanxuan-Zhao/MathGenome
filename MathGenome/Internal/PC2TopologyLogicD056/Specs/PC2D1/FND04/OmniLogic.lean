import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.Omniscience

namespace PC2D1.FND04.OmniLogic.Expected
open BinaryTheory Omniscience

def zeroEquivalence : Prop :=
  let a : Tm .seq := .var 0
  HA_bin ∅ (.all .seq 0 (.conj (.imp (N a).neg (Z a)) (.imp (Z a) (N a).neg)))

def comparison : Prop :=
  HA_bin ∅ (.conj (.imp LPO (.conj WLPO MP)) (.imp (.conj WLPO MP) LPO))

def parity : Prop :=
  HA_bin ∅ (.all .num 0 (.all .num 1
    (.neg (.equal (mul (.var 0) (numeral 2))
      (succ (mul (.var 1) (numeral 2)))))))

def lesser : Prop := HA_bin ∅ (.imp WLPO LLPO)

end PC2D1.FND04.OmniLogic.Expected
