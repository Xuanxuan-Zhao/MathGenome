import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.RMSyntax

namespace PC2D1.FND05.RMDecisionCoherence
open PC2D1.FND04 TwoSort RM RMModelData RMSyntax
open Arithmetic (zero)
local infixr:35 " ⋏ " => both
local infixr:32 " ⋎ " => either
local infixr:28 " ⟹ " => entails

def Expected.coherence : Prop := ∀ L : Nat, Derives RCA0
  ((every fun k => every fun s => every fun t => every fun b =>
    every fun d => every fun a => every fun c => every fun e =>
    validInput L k s b d a ⋏ validInput L k t b d a ⋏
    (substP L k s b d a c ⋎ (RMModelData.eq a c ⋏
      every fun i => below i k ⟹ reads b d i i)) ⋏ substP L k t b d a e ⟹
    inst L zero (variableCode zero) c e) 0)

end PC2D1.FND05.RMDecisionCoherence
