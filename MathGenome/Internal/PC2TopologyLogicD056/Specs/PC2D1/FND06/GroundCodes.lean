import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.AbsoluteTree

universe u
namespace PC2D1.FND06.GroundCodes
open JointFoundations.FND02 JointFoundations.FND02.Core Core.Omega Core.Absolute
open Core.Recursion

/-- Countable well-founded circuits. At each node take the union of the
children and the indicated coordinate tests, optionally negating the union.
A cylinder is a finite intersection of coordinate tests. Tables are read
only on natural indices, and the first coordinate of an edge is the child. -/
structure Code (M : Type u) where
  nodes : M
  edges : M
  root : M
  neg : M
  indices : M
  digits : M

variable {M : Type u} (E : M → M → Prop)

def liftCode {S : Set M} (c : Code S) : Code M :=
  ⟨c.nodes.val,c.edges.val,c.root.val,c.neg.val,c.indices.val,c.digits.val⟩

def Valid (o : M) (c : Code M) : Prop :=
  E c.root c.nodes ∧ incl E c.nodes o ∧ minimalProperty E c.nodes c.edges

def Hit (o : M) (c : Code M) (x i g : M) : Prop :=
  (∃ j, graphValue E g j o) ∨
  ∃ j, E j o ∧ graphValue E c.indices i j ∧
    ∃ k, E k o ∧ graphValue E c.digits i k ∧ graphValue E x j k

/-- Truth is tagged by omega and falsity by the root index. -/
def Step (o : M) (c : Code M) (x i g y : M) : Prop :=
  let yes := Hit E o c x i g ↔ ¬ E i c.neg
  (yes ∧ y = o) ∨ (¬ yes ∧ y = c.root)

def Assignment (o : M) (c : Code M) (x f : M) : Prop :=
  graphOn E f c.nodes ∧ ∀ i, E i c.nodes →
    ∃ b, predecessors E c.nodes c.edges i b ∧ ∃ g, isRestriction E f b g ∧
      ∃ y, graphValue E f i y ∧ Step E o c x i g y

def Holds (o : M) (c : Code M) (x : M) : Prop :=
  ∃ f, Assignment E o c x f ∧ graphValue E f c.root o

def Included (o a : M) (c d : Code M) : Prop :=
  ∀ x, finiteSeq E a o x → Holds E o c x → Holds E o d x

def Two (a : M) : Prop :=
  ∃ z, voidSet E z ∧ ∃ b, nextSet E z b ∧ nextSet E b a

def Word (o a s : M) : Prop := ∃ k, E k o ∧ finiteSeq E a k s

def OpenTable (o a U : M) : Prop := ∀ s, E s U → Word E o a s

def Inside (U x : M) : Prop := ∃ s, E s U ∧ incl E s x

def DenseTable (o a U : M) : Prop :=
  ∀ s, Word E o a s → ∃ t, Word E o a t ∧ incl E s t ∧ Inside E U t

/-- Compare finite cardinalities by matching each input to a distinct output.
The graph may be restricted to the indicated finite domain. -/
def Fits (P Q : M → Prop) : Prop :=
  ∃ f, (∀ x, P x → ∃ y, Q y ∧ graphValue E f x y) ∧
    ∀ x z y, P x → P z → graphValue E f x y → graphValue E f z y → x = z

def Copies (a n : M) (P : M → Prop) (p : M) : Prop :=
  ∃ s, finiteSeq E a n s ∧ ∃ t, P t ∧ kuratowski E s t p

/-- At depth k the union of all listed cylinders of lengths ≤ k
occupies at most a 2^(-n) fraction of the level. -/
def MassBound (o a U n : M) : Prop :=
  ∀ k, E k o → Fits E (Copies E a n (fun t => finiteSeq E a k t ∧ Inside E U t))
    (finiteSeq E a k)

/-- The complement has mass ≥ 2^(-n), uniformly on finite levels. -/
def Thick (o a U : M) : Prop :=
  ∃ n, E n o ∧ ∀ k, E k o → Fits E (finiteSeq E a k)
    (Copies E a n (fun t => finiteSeq E a k t ∧ ¬ Inside E U t))

inductive Ideal where
  | null
  | meager

def Cover (o a : M) (I : Ideal) (f : M) : Prop :=
  graphOn E f o ∧ ∀ n, E n o → ∀ U, graphValue E f n U →
    OpenTable E o a U ∧ match I with
      | .null => MassBound E o a U n
      | .meager => DenseTable E o a U

def Covered (o : M) (I : Ideal) (f x : M) : Prop :=
  match I with
  | .null => ∀ n, E n o → ∀ U, graphValue E f n U → Inside E U x
  | .meager => ∃ n, E n o ∧ ∃ U, graphValue E f n U ∧ ¬ Inside E U x

def Small (o a : M) (I : Ideal) (c : Code M) : Prop :=
  ∃ f, Cover E o a I f ∧ ∀ x, finiteSeq E a o x → Holds E o c x → Covered E o I f x

def Positive (o a : M) (I : Ideal) (c : Code M) : Prop :=
  match I with
  | .null => ∃ U, OpenTable E o a U ∧ Thick E o a U ∧
      ∀ x, finiteSeq E a o x → ¬ Inside E U x → Holds E o c x
  | .meager => ∃ s, Word E o a s ∧ ∃ f, Cover E o a .meager f ∧
      ∀ x, finiteSeq E a o x → incl E s x → ¬ Covered E o .meager f x → Holds E o c x

namespace Expected
def recursion : Prop :=
  ∀ {N : Type u} [Nonempty N] (F : N → N → Prop), SetTheory.models F Core.ZFC →
    ∀ o, leastInductive F o → ∀ c, Valid F o c → ∀ x, ∃! f, Assignment F o c x f

def interpretation : Prop :=
  ∀ {N : Type u} [Nonempty N] (F : N → N → Prop), SetTheory.models F Core.ZFC →
    ∀ S : Set N, SetTheory.transitiveModel F S Core.ZFC →
    ∀ o : S, leastInductive (sub F S) o → ∀ c : Code S,
    (Valid (sub F S) o c ↔ Valid F o.val (liftCode c)) ∧
    (Valid (sub F S) o c → ∀ x : S, Holds (sub F S) o c x ↔ Holds F o.val (liftCode c) x.val)

def inclusion : Prop :=
  ∀ {N : Type u} [Nonempty N] (F : N → N → Prop), SetTheory.models F Core.ZFC →
    ∀ S : Set N, SetTheory.transitiveModel F S Core.ZFC →
    ∀ o a : S, leastInductive (sub F S) o → (a = o ∨ Two (sub F S) a) →
    ∀ c d, Valid (sub F S) o c → Valid (sub F S) o d →
    (Included (sub F S) o a c d ↔ Included F o.val a.val (liftCode c) (liftCode d))

def regularity : Prop :=
  ∀ {N : Type u} [Nonempty N] (F : N → N → Prop), SetTheory.models F Core.ZFC →
    ∀ o a, leastInductive F o → Two F a → ∀ c, Valid F o c →
    ∀ I, ¬ Small F o a I c ↔ Positive F o a I c

def ideals : Prop :=
  ∀ {N : Type u} [Nonempty N] (F : N → N → Prop), SetTheory.models F Core.ZFC →
    ∀ S : Set N, SetTheory.transitiveModel F S Core.ZFC →
    ∀ o a : S, leastInductive (sub F S) o → Two (sub F S) a →
    ∀ c, Valid (sub F S) o c → ∀ I,
    (Small (sub F S) o a I c ↔ Small F o.val a.val I (liftCode c)) ∧
    (∀ f : S, Cover (sub F S) o a I f ↔ Cover F o.val a.val I f.val) ∧
    (∀ f : S, Cover (sub F S) o a I f →
      ((∀ x, finiteSeq (sub F S) a o x → Holds (sub F S) o c x → Covered (sub F S) o I f x) ↔
       (∀ x, finiteSeq F a.val o.val x → Holds F o.val (liftCode c) x → Covered F o.val I f.val x)))

/-- The same ground code describes the cylinder on both real domains,
including on reals belonging only to the outer model. -/
def cylinders : Prop :=
  ∀ {N : Type u} [Nonempty N] (F : N → N → Prop), SetTheory.models F Core.ZFC →
    ∀ S : Set N, SetTheory.transitiveModel F S Core.ZFC →
    ∀ o a s : S, leastInductive (sub F S) o → incl (sub F S) a o →
    Word (sub F S) o a s → ∃ c : Code S, Valid (sub F S) o c ∧
      (∀ x : S, finiteSeq (sub F S) a o x → (Holds (sub F S) o c x ↔ incl (sub F S) s x)) ∧
      (∀ x, finiteSeq F a.val o.val x → (Holds F o.val (liftCode c) x ↔ incl F s.val x))

end Expected
end PC2D1.FND06.GroundCodes
