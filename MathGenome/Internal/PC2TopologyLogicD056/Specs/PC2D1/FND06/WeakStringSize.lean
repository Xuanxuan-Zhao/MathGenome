import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.WeakCodes

namespace PC2D1.FND06.WeakStringSize
open JointFoundations.FND02 WeakCodes
local notation "v0" => none
local notation "v1" => some none

def sizeSentence : L.Sentence :=
  Core.univ (Core.univ ((WeakTheory.omega v1 ⊓ syntaxTree v1 v0).imp (countable v1 v0)))

def Expected.result : Prop := WeakTheory.provable sizeSentence
end PC2D1.FND06.WeakStringSize
