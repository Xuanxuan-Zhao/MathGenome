import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.InternalOddRound
open JointFoundations.FND02 JointFoundations.FND02.Core
namespace PC2D1.FND06.InternalOddDefinability.Expected
open TypeRecords LiftData ResponseTree D01_09e1 Homogeneity InternalIteration
universe u
def step : Prop :=
  ∀ {M : Type u} [Nonempty M] (W : World M) (P : Data M) (A : M)
    (H : {C // Hierarchy W C}) (T L L₁ R Γ : M), assumptions W P A →
    Defined W H → listing W P T → indiscernibles W P H L L₁ →
    construction W P H T L L₁ R Γ →
    Reflection.Def₂ W.r (InternalOddRound.Step W P T L R Γ)
end PC2D1.FND06.InternalOddDefinability.Expected
