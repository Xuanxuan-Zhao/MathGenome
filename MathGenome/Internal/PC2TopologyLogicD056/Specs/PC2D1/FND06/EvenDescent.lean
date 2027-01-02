import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.EvenRound

open JointFoundations.FND02 JointFoundations.FND02.Core JointFoundations.FND02.Reflection
namespace PC2D1.FND06.EvenDescent
open TypeRecords LiftData ResponseTree D01_09e1 PreExtender OddRound FixedDelta Iteration ExtenderTruth EvenRound
universe u

def minimalExpected : Prop :=
  ∀ {M : Type u} [Nonempty M] (W : World M) {S P Y : Iteration.Stage.{u}}
    (e : Active S P Y) (s : S.X → M) (p : P.X → M),
    SetTheory.models W.r Core.ZFC → modelsZF S.r →
    View (base W) S s → View (base W) P p →
    (∀ i : e.B.K, p (ground i) = s i.val) →
    (∀ o, Omega.leastInductive S.r o →
      Omega.leastInductive W.r (s o) ∧
      ∀ t, graphOn W.r t (s o) → ∀ f : Below S.r o → S.X,
        (∀ i, graphValue W.r t (s i.val) (s (f i))) →
        ∃ g, graphOn S.r g o ∧ ∀ i, graphValue S.r g i.val (f i)) →
    let k := fun x : Rep e.B => W.pair (p x.1.val) (s x.2.val)
    let r := fun x z => ∃ a b : Rep e.B, k a = x ∧ k b = z ∧ atom e.F e.B.s a b
    Def₂ W.r r →
    ∀ L, (∀ x, W.r x L → ∃ a, k a = x) → (∃ x, W.r x L) →
      ∃ x, W.r x L ∧ ∀ z, W.r z L → ¬ r z x

end PC2D1.FND06.EvenDescent
