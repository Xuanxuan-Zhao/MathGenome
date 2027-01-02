import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.RMTruthRename

namespace PC2D1.FND05.RMTruthPass
open PC2D1.FND04 TwoSort RM RMModelData RMSyntax RMTruthRename
local infixr:35 " ⋏ " => both
local infixr:28 " ⟹ " => entails

def Expected.passRename : Prop := ∀ L : Nat, Derives RCA0 ((languageP L ⟹
  every fun k => every fun l => every fun b => every fun d => every fun a =>
    validInput L k l b d a ⟹ someNum fun z =>
      substP L k l b d a z ⋏ renameP L (slots k b d) a z) 0)

end PC2D1.FND05.RMTruthPass
