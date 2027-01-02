import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.InternalOddRound

open JointFoundations.FND02 JointFoundations.FND02.Core
namespace PC2D1.FND06.InternalOddLegality
open TypeRecords LiftData InternalOddRound
universe u

/-- The three fields of TypeArchive.Inclusion for the carrier projection.
The structure itself lives in the upstream implementation. -/
def Included {M : Type u} [Nonempty M] (W : World M) (P : Data M) (c a : M)
    [Nonempty (Carrier W P c a)] (U : World (Carrier W P c a)) : Prop :=
  modelsZF U.r ∧ modelsZF W.r ∧ ∀ x z, W.r z x.val ↔ ∃ y, U.r y x ∧ y.val = z

def Expected.legal : Prop :=
  ∀ {M : Type u} [Nonempty M] (W : World M) (P : Data M) (A : M), assumptions W P A →
    ∀ (c a : M) [Nonempty (Carrier W P c a)] (U : World (Carrier W P c a)),
    Included W P c a U →
    ∀ (D : Data (Carrier W P c a)) (A' : Carrier W P c a), assumptions U D A' →
    D.ω.val = P.ω → D.δ.val = P.δ →
    ∀ e : Over U, inV U e.E.graph D.δ → Inacc U e.B.κ → Inacc U e.B.support →
    ExactStrength U e e.B.support → W.r P.θ e.B.κ.val → W.r e.B.support.val P.δ →
    let S := InternalIteration.Domain W.r P.ω c a
    InternalIteration.Legal W.r S S P.ω e.B.κ.val e.B.support.val e.E.graph.val

end PC2D1.FND06.InternalOddLegality
