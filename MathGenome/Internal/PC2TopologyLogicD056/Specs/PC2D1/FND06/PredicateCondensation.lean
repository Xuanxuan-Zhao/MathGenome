import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.CountableLevels

universe u
namespace PC2D1.FND06.CountableLevels.Expected
open JointFoundations.FND02 JointFoundations.FND02.Core
open Core.Absolute Core.Omega Core.Truth Codes
open PC2D1.FND06.Constructible

def realStages : Prop :=
  ∀ {M : Type u} [Nonempty M] (E : M → M → Prop) (o r : M)
    (D : Machine E o) (P : Programs) (T : Finset L.Sentence),
    Context D P → Core.satisfies E Core.choiceAx default → setIncl E r o →
    (T : L.Theory) ⊆ Core.ZF →
    (∀ (S : Set M) [Nonempty S], Down E S → Models (sub E S) T → Agreement E S P) →
    (∀ x, x ∈ relativeL E P r) → RealStages E P o r

end PC2D1.FND06.CountableLevels.Expected
