import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.WeakCodes
namespace PC2D1.FND06.WeakGrafting
open JointFoundations.FND02 FirstOrder.Language PC2D1.FND06.WeakCodes
local notation "v0" => none
local notation "v1" => some none
local notation "v2" => some (some none)
local notation "v3" => some (some (some none))
local notation "v4" => some (some (some (some none)))
local notation "v5" => some (some (some (some (some none))))
def graftSentence : L.Sentence :=
  Core.univ (Core.univ (Core.univ (Core.univ
    ((WeakTheory.omega v3 ⊓ supply v3 v2 ⊓ Core.exactSet (coded v4 v3 v2 v0) v0).imp
      (Core.ball v0 (Core.bex v1 (complement v3 v1 v0)) ⊓
       Core.univ ((WeakTheory.sequence v1 v4 v0).imp (Core.bex v1 (joined v5 v1 v0))))))))

def Expected.result : Prop := WeakTheory.provable (truthSentence.imp graftSentence)
end PC2D1.FND06.WeakGrafting
