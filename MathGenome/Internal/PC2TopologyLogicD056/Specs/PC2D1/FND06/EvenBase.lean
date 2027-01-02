import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.EvenRound

open JointFoundations.FND02 JointFoundations.FND02.Core JointFoundations.FND02.Reflection
namespace PC2D1.FND06.EvenBase
open TypeRecords LiftData ResponseTree D01_09e1 PreExtender OddRound FixedDelta Iteration DomainCopy EvenRound
universe u

structure Prepared {M : Type u} [Nonempty M] {W : World M} {P : Data M} {n : ℕ}
    (D : ThroughOdd W P n) (U : World (D.t.M (2*n)).X)
    (V : World (D.t.M (2*n+1)).X) (κ : (D.t.M (2*n)).X) (e : Over V) where
  B : PreExtender.Base (D.t.M (2*n+1)).X (D.t.M (2*n)).X
  supply : B.r = (D.t.M (2*n+1)).r
  parent : B.s = (D.t.M (2*n)).r
  cut : B.cut = κ
  supplier : ChangeBase.supplier B = e.B
  coord : ∀ j : B.K, D.p (2*n) (ExtenderTruth.ground j) = D.p (2*n+1) j.val
  agree : ChangeBase.Agree B
  G : Extender (ChangeBase.supplier B)
  he : HEq G e.E
  F : Short B
  uses : ChangeBase.Uses G.toShort F
  fragment : ExtenderTruth.Fragment B
  H : Shared F e.E.toShort (fun x z => D.p (2*n) x = D.p (2*n+1) z)
  seeds : ∀ j, (H.l j).val = j.val
  L : ℕ → (D.t.M (2*n)).X
  R : ℕ → (D.t.M (2*n+1)).X
  left : Tower B L
  right : Tower e.B R
  segments : ∀ j, Segment B e.B (fun x z => D.p (2*n) x = D.p (2*n+1) z) (L j) (R j)
  start : ∀ x, e.B.s x (R 0) ↔ inV V x e.B.κ

def normalizeExpected : Prop :=
  ∀ {M : Type u} [Nonempty M] {V : World M} (e : Over V), ChangeBase.supplier e.B = e.B

def prepareExpected : Prop :=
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
      Nonempty (EvenBase.Prepared D U V κ e)

end PC2D1.FND06.EvenBase
