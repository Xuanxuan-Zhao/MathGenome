import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.Partition

namespace PC2D1.FND04.InterpolateJ
open FirstOrder PC2D1.FND04.FOL PC2D1.FND04.Sequents PC2D1.FND04.Partition
universe u v

def Expected.signedInterpolation : Prop :=
  ∀ {L : Language.{u,v}} [DecidableEq (Pure L)] [L.IsRelational]
    {Γ : Context L} {C : Pure L}, Nonempty (LJ true Γ C) →
    ∀ Γ₁ Γ₂, LJPartition Γ C Γ₁ Γ₂ → ∃ I, LJInterpolant Γ₁ Γ₂ C I

end PC2D1.FND04.InterpolateJ
