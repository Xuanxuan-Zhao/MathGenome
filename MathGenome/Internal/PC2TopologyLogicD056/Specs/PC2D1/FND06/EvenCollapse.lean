import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.EvenBase

open JointFoundations.FND02 JointFoundations.FND02.Core JointFoundations.FND02.Reflection
namespace PC2D1.FND06.EvenCollapse
open TypeRecords LiftData ResponseTree D01_09e1 PreExtender OddRound FixedDelta Iteration DomainCopy EvenRound
universe u

def applicationExpected : Prop :=
  ∀ {M : Type u} [Nonempty M] (W : World M) (P : Data M) A, assumptions W P A →
    ∀ (n : ℕ) (D : ThroughOdd W P n),
    let i := 2*n
    let a := i+1
    let E := D.t.M i
    let O := D.t.M a
    ∀ (U : World E.X) (V : World O.X), U.r = E.r → V.r = O.r →
      ∀ κ (e : Over V), Inacc U κ → D.p a e.B.κ = D.p i κ →
      (∀ c, D.t.At i c → aboveOmega U κ c.B.support) →
      inV V e.E.graph (D.j a P.δ) → Inacc V e.B.support → ExactStrength V e e.B.support →
      W.r P.θ (D.p a e.B.κ) → W.r (D.p a e.B.support) P.δ →
      (∀ j c, D.t.At j c → Smaller (S := D.t.M j) (T := O) c.B.support e.B.support) →
      ∃ (Y : Iteration.Stage.{u}) (f : Active O E Y) (y : Y.X → M),
        RealStep (V := base W) f (D.p a) (D.p i) y ∧
        ChangeBase.supplier f.B = e.B ∧ HEq f.E e.E ∧ f.B.cut = κ ∧
        Def₂ W.r (fun x z => ∃ w, D.p i w = x ∧ y (f.map w) = z) ∧
        Reflection.D W.r (fun s : Unit → M => ∃ w, y w = s ()) ∧
        y (f.map (D.j i P.δ)) = P.δ ∧
        ∃ H : Shared f.F e.E.toShort (fun x z => D.p i x = D.p a z),
        (∀ j, (H.l j).val = j.val) ∧
        ∃ L R, Tower f.B L ∧ Tower e.B R ∧
        (∀ j, Segment f.B e.B (fun x z => D.p i x = D.p a z) (L j) (R j)) ∧
        ∀ x, e.B.s x (R 0) ↔ inV V x e.B.κ

end PC2D1.FND06.EvenCollapse
