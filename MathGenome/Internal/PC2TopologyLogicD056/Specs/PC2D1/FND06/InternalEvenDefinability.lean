import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.InternalEvenRound

open JointFoundations.FND02 JointFoundations.FND02.Core
namespace PC2D1.FND06.InternalEvenDefinability.Expected
open TypeRecords LiftData ResponseTree D01_09e1
universe u

def step : Prop :=
  ∀ {M : Type u} [Nonempty M] (W : World M) (P : Data M) (A : M)
    (H : {C // Hierarchy W C}) (T L L₁ R Γ : M), assumptions W P A →
    Defined W H → listing W P T → indiscernibles W P H L L₁ →
    construction W P H T L L₁ R Γ →
    ∀ β C J gap L₂ L₃ J₁, (PreExtender.IsOrdinal W.r β ∧ W.r P.δ β ∧ TypeRecords.Domain W C ∧
      inV W P.S C ∧ W.r C β ∧ TypeRecords.Domain W L ∧ TypeRecords.Domain W J ∧
      W.r β L ∧ W.r L J ∧ TypeRecords.Domain W gap ∧ W.r L gap ∧ W.r gap J ∧
      Internal.Succ W L L₁ ∧ Internal.Succ W L₁ L₂ ∧ Internal.Succ W L₂ L₃ ∧
      Internal.Succ W J J₁ ∧ W.r L₃ J₁ ∧ D01_09c5.InternalTops W H P.δ β L J L₁ L₃ J₁) →
    Reflection.Def₂ W.r (InternalEvenRound.Step W P T L J R Γ)

end PC2D1.FND06.InternalEvenDefinability.Expected
