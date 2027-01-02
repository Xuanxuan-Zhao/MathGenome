import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.EvenRound

open JointFoundations.FND02 JointFoundations.FND02.Core JointFoundations.FND02.Reflection
namespace PC2D1.FND06
open TypeRecords LiftData ResponseTree D01_09e1 PreExtender OddRound FixedDelta Iteration DomainCopy EvenRound
universe u

def EvenFlat.agreementExpected : Prop :=
   ∀ {M : Type u} [Nonempty M] (W : World M) (P : Data M) A, assumptions W P A →
    ∀ (n k : ℕ) (D : ThroughOdd W P n), 0 < n →
    let i := 2*n
    let a := i+1
    ∀ (U : World (D.t.M i).X) (V : World (D.t.M a).X),
      U.r = (D.t.M i).r → V.r = (D.t.M a).r →
      ∀ κ b K B r, Inacc U κ → Internal.Record U (U.num (k+2)) κ b →
      D.p a K = D.p i κ → D.p a B = D.p i b →
      (∀ c, D.t.At i c → aboveOmega U κ c.B.support) →
      flat U (U.num (k+2)) κ b (U.num (k+1)) r →
      ∃ r', D.p i r = D.p a r' ∧ flat V (V.num (k+2)) K B (V.num (k+1)) r'

end PC2D1.FND06
