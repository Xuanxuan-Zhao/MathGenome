import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.InternalOddRound

open JointFoundations.FND02 JointFoundations.FND02.Core
namespace PC2D1.FND06.InternalOddImages
open TypeRecords LiftData ResponseTree D01_09e1 InternalIteration InternalOddRound
universe u

def Expected.images : Prop :=
  ∀ {M : Type u} [Nonempty M] (W : World M) (P : Data M) (A : M)
    (H : {C // Hierarchy W C}) (T L L₁ R Γ : M), assumptions W P A →
    Defined W H → listing W P T → indiscernibles W P H L L₁ →
    construction W P H T L L₁ R Γ →
    ∀ c a, InternalIteration.Finite W.r P.ω c a → Bounds W P c a →
    InternalStages.Result W.r P.ω c a ∧
    ∀ i, Node W.r P.ω c i →
    ∃ (_ne : Nonempty (Carrier W P c i)) (U : World (Carrier W P c i)),
      (∀ x y, U.r x y ↔ W.r x.val y.val) ∧
      ∃ (D : Data (Carrier W P c i)) (A' : Carrier W P c i) (H' : {C // Hierarchy U C}) (L' L₁' R' Γ' T' : Carrier W P c i),
        Defined U H' ∧ assumptions U D A' ∧ construction U D H' T' L' L₁' R' Γ' ∧
        ImageAt W P c i Γ Γ'.val ∧ ImageAt W P c i R R'.val ∧
        ImageAt W P c i P.S D.S.val ∧ ImageAt W P c i P.γ D.γ.val ∧
        T'.val = T ∧ D.X.val = P.X ∧ D.Y.val = P.Y ∧ D.ω.val = P.ω ∧
        D.δ.val = P.δ ∧ D.θ.val = P.θ ∧
        ∀ q, InTree W P c i R q → ∃ Q, Q.val = q ∧ U.r Q R'

end PC2D1.FND06.InternalOddImages
