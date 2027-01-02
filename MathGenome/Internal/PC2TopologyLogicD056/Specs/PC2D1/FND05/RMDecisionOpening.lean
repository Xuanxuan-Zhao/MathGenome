import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.RMSyntax

namespace PC2D1.FND05.RMDecisionOpening
open PC2D1.FND04 TwoSort RM RMModelData
open Arithmetic (zero)
local infixr:28 " ⟹ " => entails

def Expected.opening : Prop := ∀ L : Nat, Derives RCA0
  ((every fun x => every fun a => every fun y => every fun u => every fun s => every fun c =>
    inst L zero (variableCode zero) (exCode x a) (exCode y u) ⟹
    inst L y (variableCode s) u c ⟹ inst L x (variableCode s) a c) 0)

end PC2D1.FND05.RMDecisionOpening
