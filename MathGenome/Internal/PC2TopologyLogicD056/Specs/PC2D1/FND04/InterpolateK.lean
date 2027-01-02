import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.Partition

namespace PC2D1.FND04.InterpolateK
open FirstOrder FOL Sequents Partition
universe u v

def Expected.interpolate : Prop :=
  ∀ {L : Language.{u,v}} [DecidableEq (Pure L)] [L.IsRelational]
    {Γ Δ : Context L}, LK true Γ Δ →
    ∀ (Γ₁ Δ₁ Γ₂ Δ₂ : Context L), LKPartition Γ Δ Γ₁ Δ₁ Γ₂ Δ₂ →
      ∃ I, LKInterpolant Γ₁ Δ₁ Γ₂ Δ₂ I

end PC2D1.FND04.InterpolateK
