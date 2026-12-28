import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.SatisfactionFormula

open FirstOrder FirstOrder.Language
universe w
namespace JointFoundations.FND02.Core.Truth
open Codes Omega
variable {M : Type w} {E : M → M → Prop} {o : M}

def StructureOK (E : M → M → Prop) (b : Bool) (m e a : M) :=
  ¬ voidSet E m ∧ (∀ p, E p e → ∃ x, E x m ∧ ∃ y, E y m ∧ kuratowski E x y p) ∧
  (b = true → incl E a m)

def Sub (E : M → M → Prop) (b : Bool) (m e a l f u : M) :=
  StructureOK E b m e a ∧ StructureOK E b l f u ∧ incl E m l ∧
    ∀ x, E x m → (b = true → (E x a ↔ E x u)) ∧
      ∀ y, E y m → (graphValue E e x y ↔ graphValue E f x y)

def Key (E : M → M → Prop) (c s h k : M) :=
  ∃ p, kuratowski E s h p ∧ kuratowski E c p k
def Holds (E : M → M → Prop) (r c s h : M) :=
  ∃ k, E k r ∧ Key E c s h k

variable (D : Machine E o)
local notation "Z" => D.ops.zero
local notation "N" => Num E o

def readVar (s h : M) (x : N) (v : M) :=
  ∃ i : N, (D.ops.pair Z i = x ∧ graphValue E s i.val v) ∨
    (D.ops.pair (D.ops.succ i) Z = x ∧ graphValue E h i.val v)

def Branch (m e a r : M) (n : N) (s h : M) (t x y : N) :=
  (∃ v w, readVar D s h x v ∧ readVar D s h y w ∧
    ((t = D.ops.num 0 ∧ v = w) ∨ (t = D.ops.num 1 ∧ graphValue E e v w))) ∨
  (t = D.ops.num 2 ∧ ∃ v, E v a ∧ readVar D s h x v) ∨
  (t = D.ops.num 3 ∧ (Holds E r x.val s h → Holds E r y.val s h)) ∨
  (t = D.ops.num 4 ∧ ∀ v, E v m → ∃ g, appended E h n.val v g ∧ Holds E r x.val s g)

def Step (m e a r : M) (n c : N) (s h : M) :=
  ∃ t x y : N, D.ops.mkNode t x y = c ∧ Branch D m e a r n s h t x y

def Rows (b : Bool) (m e a : M) (cut : N → Prop) (r k : M) :=
  ∃ n c : N, D.accepts b n c ∧ cut c ∧
    ∃ s h, Key E c.val s h k ∧ finiteSeq E m o s ∧ finiteSeq E m n.val h ∧
      Step D m e a r n c s h

def Graph (b : Bool) (m e a r : M) :=
  ∀ k, E k r ↔ Rows D b m e a (fun _ => True) r k

def depth (c : N) := D.compute .depth Z Z c
def width (c : N) := D.compute .width Z Z c
def LocalAt (c : N) (s t : M) :=
  ∀ i : N, D.compute .occurs i Z c ≠ Z → ∀ v, graphValue E s i.val v ↔ graphValue E t i.val v

variable [Nonempty M]
def TrueAt (E : M → M → Prop) (P : Programs) (b : Bool) (m e a c s : M) :=
  satisfies E (satisfaction P b 0 1 2 3 4) ![m,e,a,c,s]

def OnTuple (P : Programs) (b : Bool) (m e a : M) (c : N) (q : M) :=
  ∃ s, finiteSeq E m o s ∧ isRestriction E s (width D c).val q ∧ TrueAt E P b m e a c.val s

def TupleAgreement (P : Programs) (b : Bool) (m e a l f u : M) :=
  ∀ c : N, D.accepts b Z c → ∀ q, finiteSeq E m (width D c).val q →
    (OnTuple D P b m e a c q ↔ OnTuple D P b l f u c q)

end JointFoundations.FND02.Core.Truth

open JointFoundations.FND02 JointFoundations.FND02.Core JointFoundations.FND02.Core.Omega
open JointFoundations.FND02.Codes JointFoundations.FND02.Core.Truth
namespace Specs.JointFoundations.FND02

def internalTruth_type : Prop :=
  ∀ {M : Type w} [Nonempty M] (E : M → M → Prop), modelsZF E →
  ∀ o, leastInductive E o → ∀ (D : Machine E o) (P : Programs), D.Laws → D.represents P →
  ∀ b m e a, StructureOK E b m e a →
    (∃! r, Graph D b m e a r) ∧
    (∀ r, Graph D b m e a r → ∀ c s,
      TrueAt E P b m e a c s ↔ Holds E r c s D.ops.zero.val) ∧
    (∀ c : Num E o, D.accepts b D.ops.zero c →
      (∀ s t, finiteSeq E m o s → finiteSeq E m o t → LocalAt D c s t →
        (TrueAt E P b m e a c.val s ↔ TrueAt E P b m e a c.val t)) ∧
      ∀ q, finiteSeq E m (width D c).val q →
        (∃ s, finiteSeq E m o s ∧ isRestriction E s (width D c).val q) ∧
        ∀ s, finiteSeq E m o s → isRestriction E s (width D c).val q →
          (OnTuple D P b m e a c q ↔ TrueAt E P b m e a c.val s))

def elementaryTruth_type : Prop :=
  ∀ {M : Type w} [Nonempty M] (E : M → M → Prop), modelsZF E →
  ∀ o, leastInductive E o → ∀ (D : Machine E o) (P : Programs), D.Laws → D.represents P →
  ∀ b m e a l f u,
    satisfies E (inclusion P b 0 1 2 3 4 5) ![m,e,a,l,f,u] ↔
      Sub E b m e a l f u ∧ TupleAgreement D P b m e a l f u

def externalTruth_type : Prop :=
  ∀ (K : Language.{0,0}) (M : Type w) [K.Structure M] [Nonempty M],
    (∃! S : JointFoundations.FND03.Satisfaction K ℕ M, JointFoundations.FND03.Satisfies S) ∧
    (∀ n (p : K.BoundedFormula ℕ n) (s t : ℕ → M) (h : Fin n → M),
      (∀ i ∈ p.freeVarFinset, s i = t i) → (p.Realize s h ↔ p.Realize t h)) ∧
    ∀ n (p q : K.BoundedFormula ℕ n) (r : K.BoundedFormula ℕ (n+1)) (s : ℕ → M) (h : Fin n → M),
      (p.not.Realize s h ↔ ¬ p.Realize s h) ∧
      ((p ⊓ q).Realize s h ↔ p.Realize s h ∧ q.Realize s h) ∧
      (r.ex.Realize s h ↔ ∃ v : M, r.Realize s (Fin.snoc h v))

end Specs.JointFoundations.FND02
