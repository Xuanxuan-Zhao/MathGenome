import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.OddRound
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.PrefixAgreement

open JointFoundations.FND02
namespace PC2D1.FND06.OddBase
open TypeRecords LiftData OddRound ResponseTree PreExtender ExtenderTruth ChangeBase DomainCopy
universe u

/-- The two sequences start at the respective critical ranks and take
actual power sets in their own models at every successor. -/
structure Prepared {M : Type u} [Nonempty M] {W : World M} {P : Data M}
    {n : ℕ} (D : Prefix W P n) (i a : ℕ) (U : World (D.t.M i).X)
    (V : World (D.t.M a).X) (τ : (D.t.M a).X) (E : Over U) where
  B : Base (D.t.M i).X (D.t.M a).X
  supply : B.r = (D.t.M i).r
  parent : B.s = (D.t.M a).r
  cut : B.cut = τ
  critical : B.κ = E.B.κ
  support : B.support = E.B.support
  coord : ∀ j : B.K, D.p a (ground j) = D.p i j.val
  agree : Agree B
  ext : Extender (supplier B)
  graph : ext.graph = E.E.graph
  supplier_eq : supplier B = E.B
  ext_eq : HEq ext E.E
  F : Short B
  uses : Uses ext.toShort F
  fragment : Fragment B
  inaccessible : Iteration.Inaccessible (D.t.M i) B.support
  missing : Iteration.Missing ext.toShort B.support
  below : ∀ d, (D.t.M i).r d B.support → ¬ Iteration.Missing ext.toShort d
  shared : Shared F E.E.toShort (fun x z => D.p a x = D.p i z)
  k : ∀ j, (shared.k j).val = j.val
  l : ∀ j, (shared.l j).val = j.val
  left : ℕ → (D.t.M a).X
  right : ℕ → (D.t.M i).X
  tower : Tower B left
  tower' : Tower E.B right
  segment : ∀ j, Segment B E.B (fun x z => D.p a x = D.p i z) (left j) (right j)
  start : ∀ x, B.s x (left 0) ↔ inV V x τ
  start' : ∀ x, E.B.s x (right 0) ↔ inV U x E.B.κ
  power : ∀ j x, B.s x (left (j+1)) ↔ Sub B.s x (left j)
  power' : ∀ j x, E.B.s x (right (j+1)) ↔ Sub E.B.s x (right j)
  forward : Common shared.k (fun x z => D.p a x = D.p i z) (left 1)
  backward : Common shared.k.symm (fun z x => D.p a x = D.p i z) (right 1)

def Expected.prepare : Prop :=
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
  Nonempty (Prepared D i a U V τ E)

end PC2D1.FND06.OddBase
