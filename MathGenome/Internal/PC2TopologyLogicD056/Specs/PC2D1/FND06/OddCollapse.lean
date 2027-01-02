import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.OddBase

open JointFoundations.FND02
namespace PC2D1.FND06.OddCollapse
open TypeRecords LiftData OddRound ResponseTree PreExtender ExtenderTruth ChangeBase DomainCopy
universe u

def Expected.build : Prop :=
  ∀ {M : Type u} [Nonempty M] (W : World M) (P : Data M) (A : M), assumptions W P A →
  ∀ (n m : ℕ), m < n → ∀ D : Prefix W P n, PrefixAgreement.Rounds W D.t D.p →
  let i := 2*n
  let a := 2*m+1
  ∀ (U : World (D.t.M i).X) (V : World (D.t.M a).X),
  U.r = (D.t.M i).r → V.r = (D.t.M a).r →
  SetTheory.models U.r Core.ZFC → SetTheory.models V.r Core.ZFC →
  ∀ τ, (∀ c, D.t.At a c → aboveOmega V τ c.B.support) →
  ∀ E : Over U, D.p i E.B.κ = D.p a τ → inV U E.E.graph (D.j i P.δ) →
  W.r P.θ (D.p i E.B.κ) → W.r (D.p i E.B.support) P.δ →
  (∀ j, j < i → ∀ c, D.t.At j c → W.r (D.p j c.B.support) (D.p i E.B.support)) →
  Inacc U E.B.support → ExactStrength U E E.B.support →
  ∀ C : OddBase.Prepared D i a U V τ E,
  ∃ (Y : Iteration.Stage.{u}) (e : Iteration.Active (D.t.M i) (D.t.M a) Y) (y : Y.X → M),
    e.B = C.B ∧ HEq e.F C.F ∧ HEq e.E C.ext ∧
    FixedDelta.RealStep (V := base W) e (D.p i) (D.p a) y ∧ e.Nice ∧
    e.E.graph = E.E.graph ∧ e.B.κ = E.B.κ ∧ e.B.support = E.B.support ∧ e.B.cut = τ ∧
    Reflection.Def₂ W.r (fun x z => ∃ w, D.p a w = x ∧ y (e.map w) = z) ∧
    Reflection.D W.r (fun s : Unit → M => ∃ w, y w = s ()) ∧
    Reflection.Def₂ W.r (fun x z => ∃ f : Fn e.B, ∃ b : e.B.Lg,
      Core.kuratowski W.r (D.p a f.val) (D.p i b.val) x ∧
      y (e.repr (name e.F e.rank (f,b))) = z) ∧
    SetTheory.models Y.r Core.ZFC ∧
    D.p i e.B.κ = D.p a τ ∧
    (∃ c, D.t.At a c ∧ W.r (D.p i e.B.κ) (D.p a c.B.support)) ∧
    (∀ j, j < i → ∀ c, D.t.At j c → W.r (D.p j c.B.support) (D.p i e.B.support)) ∧
    ∃ Z : World Y.X, Z.r = Y.r

end PC2D1.FND06.OddCollapse
