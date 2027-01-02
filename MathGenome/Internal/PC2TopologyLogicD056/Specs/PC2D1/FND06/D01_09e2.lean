import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.ResponseTree

namespace PC2D1.FND06.D01_09e2
open D01_09e1 PreExtender TypeRecords LiftData ResponseTree Homogeneity
universe u

def Expected.sound : Prop :=
  ∀ {M : Type u} [Nonempty M] (W : World M) (P : Data M) (A : M)
    (H : {C // Hierarchy W C}) (T L L₁ R Γ : M),
    assumptions W P A → Defined W H → listing W P T →
    indiscernibles W P H L L₁ → construction W P H T L L₁ R Γ →
    ∀ V, (∀ a, W.r a V ↔ inV W a P.δ) →
      ∀ x, projects W.r P.ω P.X V R x → inB W P A x

end PC2D1.FND06.D01_09e2
