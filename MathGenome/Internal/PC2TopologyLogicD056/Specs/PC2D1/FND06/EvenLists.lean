import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.EvenRound
open JointFoundations.FND02 JointFoundations.FND02.Core JointFoundations.FND02.Reflection
namespace PC2D1.FND06.EvenLists
open TypeRecords LiftData ResponseTree D01_09e1 PreExtender OddRound FixedDelta Iteration ExtenderTruth EvenRound
universe u

def closedExpected : Prop :=
  ∀ {M : Type u} [Nonempty M] (W : World M) (T : Data M) A, assumptions W T A →
  ∀ (n : ℕ) (D : ThroughOdd W T n) (j : ℕ), j ≤ 2*n+1 →
    ∀ o, Omega.leastInductive (D.t.M j).r o →
      Omega.leastInductive W.r (D.p j o) ∧
      ∀ t, graphOn W.r t (D.p j o) → ∀ f : Below (D.t.M j).r o → (D.t.M j).X,
        (∀ i, graphValue W.r t (D.p j i.val) (D.p j (f i))) →
        ∃ g, graphOn (D.t.M j).r g o ∧ ∀ i, graphValue (D.t.M j).r g i.val (f i)

end PC2D1.FND06.EvenLists
