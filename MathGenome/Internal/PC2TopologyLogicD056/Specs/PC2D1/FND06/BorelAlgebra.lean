import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.BorelForcing

universe u
open JointFoundations.FND02 JointFoundations.FND02.Core Core.Omega
open PC2D1.FND06.ForceData PC2D1.FND06.ForceAtomic PC2D1.FND06.GroundCodes
namespace PC2D1.FND06.BorelForcing

def PredenseJoin {M : Type u} (E : M → M → Prop) (D : Data M) (A j : M) :=
  Join E D A j ∧ ∀ r, E r D.P → graphValue E D.T r j →
    ∃ p, E p A ∧ ∃ s, E s D.P ∧ graphValue E D.T s r ∧ graphValue E D.T s p

def HasJoins {M : Type u} (E : M → M → Prop) (D : Data M) :=
  ∀ A, incl E A D.B → ∃ j, PredenseJoin E D A j

namespace Expected

def meagerForcing : Prop :=
  ∀ (W : Set ZFSet.{u}) (h : ground W) (o a : W)
    (ho : leastInductive (rel W) o) (ha : Two (rel W) a),
    ∃ B : Data W, Presentation (rel W) o a .meager B ∧
      forcing W B.P.val B.R.val B.one.val ∧ Core.Forcing.ccc (rel W) B.P B.R ∧
      Complete (rel W) o a B ∧ Cylinders (rel W) o a .meager B ∧
      Correspondence .meager W o a B

def build : Prop :=
  ∀ {W : Set ZFSet.{u}} [Nonempty W] {o a : W} (h : ground W) (ho : leastInductive (rel W) o) (ha : Two (rel W) a)
    (I : Ideal), ∃ B, Presentation (rel W) o a I B

def presentationForcing : Prop :=
  ∀ {W : Set ZFSet.{u}} [Nonempty W] {o a : W} {I : Ideal} {B : Data W} (h : ground W) (pres : Presentation (rel W) o a I B),
    forcing W B.P.val B.R.val B.one.val

def complementClass : Prop :=
  ∀ {W : Set ZFSet.{u}} [Nonempty W] {o a : W} {I : Ideal} {B : Data W} (h : ground W) (ho : leastInductive (rel W) o)
    (pres : Presentation (rel W) o a I B) (b p) (v : graphValue (rel W) B.Q b p),
    ∃ d q, graphValue (rel W) B.Q d q ∧
      ∀ x, rel W x d ↔ finiteSeq (rel W) a o x ∧ ¬ rel W x b

def preservesFirst : Prop :=
  ∀ {W : Set ZFSet.{u}} [Nonempty W] {o : W} {B : Data W} {G : ZFSet.{u}} (h : forcing W B.P.val B.R.val B.one.val)
    (pos : Core.Forcing.isForcing (rel W) B.P B.R B.one)
    (cc : Core.Forcing.ccc (rel W) B.P B.R)
    (ho : leastInductive (rel W) o)
    (g : generic W B.P.val B.R.val G), Preserves W o B G

def correspondenceOfReadings : Prop :=
  ∀ {W : Set ZFSet.{u}} [Nonempty W] {o a : W} {I : Ideal} {B : Data W} (h : ground W) (ho : leastInductive (rel W) o)
    (ha : Two (rel W) a) (pres : Presentation (rel W) o a I B)
    (cc : Core.Forcing.ccc (rel W) B.P B.R) (joins : HasJoins (rel W) B)
    (cyl : Cylinders (rel W) o a I B)
    (forward : ∀ x, Avoids I W o a x → ∃ G, generic W B.P.val B.R.val G ∧ Reads W o a B G x)
    (backward : ∀ G, generic W B.P.val B.R.val G →
      ∃ x, finiteSeq Vmem a.val o.val x ∧ Reads W o a B G x)
    (definable : ∀ G x, generic W B.P.val B.R.val G → finiteSeq Vmem a.val o.val x →
      Reads W o a B G x → ∀ U : Set ZFSet.{u}, SetTheory.transitiveModel Vmem U Core.ZF →
        W ⊆ U → x ∈ U → G ∈ U), Correspondence I W o a B

def countableJoins : Prop :=
  ∀ {W : Set ZFSet.{u}} [Nonempty W] {o a : W} {I : Ideal} {B : Data W} (h : ground W)
    (ho : leastInductive (rel W) o) (ha : Two (rel W) a)
    (pres : Presentation (rel W) o a I B)
    (F : W) (count : Core.Forcing.atMostCountable (rel W) F)
    (all : ∀ b, rel W b F → ∃ p, graphValue (rel W) B.Q b p),
    ∃ A b j, (∀ p, rel W p A ↔ ∃ d, rel W d F ∧ graphValue (rel W) B.Q d p) ∧
      (∀ x, rel W x b ↔ ∃ d, rel W d F ∧ rel W x d) ∧
      graphValue (rel W) B.Q b j ∧ Join (rel W) B A j

end Expected
end PC2D1.FND06.BorelForcing
