import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.GroundCodes
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.Forcing
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.Antichains

universe u
open JointFoundations.FND02 JointFoundations.FND02.Core Core.Omega
open PC2D1.FND06.ForceData PC2D1.FND06.ForceAtomic PC2D1.FND06.GroundCodes
namespace PC2D1.FND06.BorelForcing

variable {M : Type u} (E : M → M → Prop) (w a : M) (I : Ideal)

def Denotes (c : Code M) (b : M) :=
  Valid E w c ∧ ∀ x, E x b ↔ finiteSeq E a w x ∧ Holds E w c x

def Below (b d : M) :=
  ∃ f, Cover E w a I f ∧ ∀ x, E x b → ¬ E x d → Covered E w I f x

/-- B and T include zero. Q sends each ground Borel set to its class. -/
structure Data (M : Type u) where
  B : M
  T : M
  Q : M
  zero : M
  P : M
  R : M
  one : M

variable (D : Data M)

def Represents (c : Code M) (p : M) :=
  ∃ b, Denotes E w a c b ∧ graphValue E D.Q b p

def Join (A j : M) :=
  E j D.B ∧ (∀ p, E p A → graphValue E D.T p j) ∧
    ∀ q, E q D.B → (∀ p, E p A → graphValue E D.T p q) → graphValue E D.T j q

def Presentation :=
  Core.Forcing.isForcing E D.B D.T D.one ∧
  E D.zero D.B ∧ (∀ p, E p D.B → graphValue E D.T D.zero p) ∧
  (∀ p, E p D.P ↔ E p D.B ∧ p ≠ D.zero) ∧
  (∀ p q, E p D.P → E q D.P → (graphValue E D.R p q ↔ graphValue E D.T p q)) ∧
  Core.Forcing.isForcing E D.P D.R D.one ∧
  (∀ c, Valid E w c → ∃ b, Denotes E w a c b) ∧
  (∀ b, (∃ c, Denotes E w a c b) ↔ ∃! p, graphValue E D.Q b p) ∧
  (∀ b p, graphValue E D.Q b p → E p D.B ∧ ∃ c, Denotes E w a c b) ∧
  (∀ p, E p D.B → ∃ b, graphValue E D.Q b p) ∧
  (∀ b d p q, graphValue E D.Q b p → graphValue E D.Q d q →
    (graphValue E D.T p q ↔ Below E w a I b d)) ∧
  (∀ c p, Represents E w a D c p → (p = D.zero ↔ Small E w a I c))

def Complete :=
  (∀ b p, graphValue E D.Q b p → ∃ d q, graphValue E D.Q d q ∧
    ∀ x, E x d ↔ finiteSeq E a w x ∧ ¬ E x b) ∧
  (∀ A, incl E A D.B → ∃ j, Join E D A j ∧
    ∀ r, E r D.P → graphValue E D.T r j →
      ∃ p, E p A ∧ ∃ s, E s D.P ∧ graphValue E D.T s r ∧ graphValue E D.T s p) ∧
  ∀ F, Core.Forcing.atMostCountable E F → (∀ b, E b F → ∃ p, graphValue E D.Q b p) →
    ∃ A b j, (∀ p, E p A ↔ ∃ d, E d F ∧ graphValue E D.Q d p) ∧
      (∀ x, E x b ↔ ∃ d, E d F ∧ E x d) ∧ graphValue E D.Q b j ∧ Join E D A j

def Cylinder (s p : M) :=
  Word E w a s ∧ ∃ b, graphValue E D.Q b p ∧
    ∀ x, E x b ↔ finiteSeq E a w x ∧ incl E s x

def Cylinders :=
  (∀ s, Word E w a s → ∃ p, E p D.P ∧ Cylinder E w a D s p) ∧
  (∀ s t p q, Cylinder E w a D s p → Cylinder E w a D t q →
    (graphValue E D.R p q ↔ incl E t s)) ∧
  (I = .meager → ∀ q, E q D.P → ∃ s p, Cylinder E w a D s p ∧ graphValue E D.R p q)

variable (W : Set ZFSet.{u}) (o two : W) (B : Data W) (G x : ZFSet.{u})

def Avoids :=
  finiteSeq Vmem two.val o.val x ∧ ∀ c : Code W, Valid (rel W) o c →
    Small (rel W) o two I c → ¬ Holds Vmem o.val (liftCode c) x

def Reads :=
  (∀ c p, Represents (rel W) o two B c p →
    (p.val ∈ G ↔ Holds Vmem o.val (liftCode c) x)) ∧
  ∀ s p, Cylinder (rel W) o two B s p → (p.val ∈ G ↔ s.val ⊆ x)

def Preserves :=
  let U := extension W B.P.val G
  SetTheory.transitiveModel Vmem U Core.ZFC ∧ W ⊆ U ∧ G ∈ U ∧
    ∀ k : W, isInitial (rel W) k → rel W o k →
      (∀ t, rel W t k → injectsInto (rel W) t o) →
      ∃ l : U, l.val = k.val ∧ isInitial (rel U) l ∧
        ∀ t : U, rel U t l → o.val ∈ t.val → ¬ isInitial (rel U) t

def Correspondence :=
  (∀ y, Avoids I W o two y → ∃! H, generic W B.P.val B.R.val H ∧ Reads W o two B H y) ∧
  ∀ H, generic W B.P.val B.R.val H →
    (∀ A j, incl (rel W) A B.B → Join (rel W) B A j →
      (j.val ∈ H ↔ ∃ p : W, rel W p A ∧ p.val ∈ H)) ∧
    Preserves W o B H ∧
    ∃! y, Avoids I W o two y ∧ Reads W o two B H y ∧ y ∈ extension W B.P.val H ∧
      ∀ U : Set ZFSet.{u}, SetTheory.transitiveModel Vmem U Core.ZF →
        W ⊆ U → y ∈ U → extension W B.P.val H ⊆ U

namespace Expected
def borelForcing : Prop :=
  ∀ W : Set ZFSet.{u}, ground W → ∀ o two : W, leastInductive (rel W) o → Two (rel W) two →
    ∀ I, ∃ B : Data W, Presentation (rel W) o two I B ∧
      forcing W B.P.val B.R.val B.one.val ∧ Core.Forcing.ccc (rel W) B.P B.R ∧
      Complete (rel W) o two B ∧ Cylinders (rel W) o two I B ∧ Correspondence I W o two B
end Expected
end PC2D1.FND06.BorelForcing
