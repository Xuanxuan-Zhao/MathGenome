import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.OddBase

open JointFoundations.FND02
namespace PC2D1.FND06.OddLower
open TypeRecords LiftData OddRound ResponseTree FixedDelta ExtenderTruth
universe u

def Expected.identify : Prop :=
  ∀ {M : Type u} [Nonempty M] (W : World M), SetTheory.models W.r Core.ZFC →
  ∀ (P : Data M) (n m : ℕ), m < n → ∀ D : Prefix W P n, PrefixAgreement.Rounds W D.t D.p →
  let i := 2*n
  let a := 2*m+1
  ∀ (U : World (D.t.M i).X) (V : World (D.t.M a).X),
  U.r = (D.t.M i).r → V.r = (D.t.M a).r →
  ∀ τ (E : Over U) (T : OddBase.Prepared D i a U V τ E)
    (Y : Iteration.Stage.{u}) (e : Iteration.Active (D.t.M i) (D.t.M a) Y) (y : Y.X → M),
  e.B = T.B → HEq e.F T.F → HEq e.E T.ext →
  RealStep (V := base W) e (D.p i) (D.p a) y →
  Reflection.Def₂ W.r (fun x z => ∃ f : Fn e.B, ∃ b : e.B.Lg,
    Core.kuratowski W.r (D.p a f.val) (D.p i b.val) x ∧
    y (e.repr (name e.F e.rank (f,b))) = z) →
  Reflection.D W.r (fun s : Unit → M => ∃ w, y w = s ()) →
  ∀ Z : World Y.X, Z.r = Y.r → SetTheory.models Z.r Core.ZFC →
  ∀ d c, D.p a d = D.p i c →
  ∀ (k : ℕ) (p : Fin (k+2) ↪ Fin (k+3)) κ b w,
  Record V (⟨τ,d⟩ : Fields _ (k+2)) →
  aboveOmega U κ E.B.support →
  D01_09c4.Changed.{u,u} U E ⟨E.B.κ,c⟩ p ⟨κ,b⟩ w →
  ∃ K b', y K = D.p i κ ∧ y b' = D.p i b ∧
    Lower Z p ⟨K,b'⟩ ⟨e.map τ,e.map d⟩

end PC2D1.FND06.OddLower
