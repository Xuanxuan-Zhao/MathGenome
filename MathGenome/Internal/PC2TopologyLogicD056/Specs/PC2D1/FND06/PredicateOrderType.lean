import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.CountableLevels

universe u
namespace PC2D1.FND06.CountableLevels
open JointFoundations.FND02 JointFoundations.FND02.Core
open Core.Absolute Core.Canonical Core.Constructible Core.Omega Core.Truth Codes
open PC2D1.FND06.Constructible

namespace Expected

def stageBounds : Prop :=
  ∀ {M : Type u} [Nonempty M] {E : M → M → Prop} {o r : M}
    {D : Machine E o} {P : Programs}, Context D P →
    Core.satisfies E Core.choiceAx default → setIncl E r o → StageBounds E P o r

def realOrder : Prop :=
  ∀ {M : Type u} [Nonempty M] {E : M → M → Prop} {o r : M}
    {D : Machine E o} {P : Programs}, Context D P →
    Core.satisfies E Core.choiceAx default → setIncl E r o →
    ∀ q c : Form (Fin 3), Laws E P true r q c → StageBounds E P o r →
      RealStages E P o r → RealOrder E o r c

end Expected
end PC2D1.FND06.CountableLevels
