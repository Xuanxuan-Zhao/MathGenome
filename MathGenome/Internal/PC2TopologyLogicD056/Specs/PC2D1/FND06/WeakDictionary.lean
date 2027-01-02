import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.WeakCodes

namespace PC2D1.FND06.WeakDictionary
open PC2D1.FND06.WeakCodes JointFoundations.FND02
local notation "v0" => none
local notation "v1" => some none
local notation "v2" => some (some none)

def orderSentence : L.Sentence :=
  Core.univ (Core.univ ((WeakTheory.omega v1 ⊓ syntaxTree v1 v0).imp
    (Core.exist (dictionary v2 v1 v0 ⊓ wellOrder v1 v0))))

def Expected.result : Prop := WeakTheory.provable orderSentence
end PC2D1.FND06.WeakDictionary
