import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.HierarchyAbsoluteness

universe w
namespace JointFoundations.FND02.Core.Canonical
open Omega Truth Constructible Absolute Codes
variable {M : Type w} (E : M → M → Prop)

def Well (m : M) (R : M → M → Prop) :=
  (∀ s, setIncl E s m → (∃ x, E x s) → ∃ x, E x s ∧ ∀ y, E y s → ¬ R y x) ∧
  (∀ x, E x m → ¬ R x x) ∧
  (∀ x, E x m → ∀ y, E y m → x = y ∨ R x y ∨ R y x) ∧
  ∀ x, E x m → ∀ y, E y m → ∀ z, E z m → R x y → R y z → R x z

def AgreeBelow (i t u : M) :=
  ∀ j, E j i → ∀ x, graphValue E t j x ↔ graphValue E u j x

def Lex (r n t u : M) :=
  ∃ i, E i n ∧ AgreeBelow E i t u ∧
    ∃ x y, graphValue E t i x ∧ graphValue E u i y ∧ graphValue E r x y

structure Presentation (M : Type w) where
  code : M
  arity : M
  tuple : M

def Earlier (r : M) (p q : Presentation M) :=
  E p.code q.code ∨ (p.code = q.code ∧
    (E p.arity q.arity ∨ (p.arity = q.arity ∧ Lex E r p.arity p.tuple q.tuple)))

variable [Nonempty M] (P : Programs) (b : Bool) (a : M)

def Presents (m x : M) (p : Presentation M) :=
  ∃ o z e s, leastInductive E o ∧ voidSet E z ∧
    (∀ w, E w e ↔ ∃ u, E u m ∧ ∃ v, E v m ∧ E u v ∧ kuratowski E u v w) ∧
    (if b then ∀ u, E u s ↔ E u m ∧ E u a else s = m) ∧
    satisfies E (sectionSyntax P b 0 1 2 3) ![o,z,p.arity,p.code] ∧
    finiteSeq E m p.arity p.tuple ∧
    satisfies E (sectionAt P b 0 1 2 3 4 5 6 7 8) ![o,z,m,e,s,p.arity,p.code,p.tuple,x]

def Least (m r x : M) (p : Presentation M) :=
  Presents E P b a m x p ∧ ∀ q, Presents E P b a m x q → ¬ Earlier E r q p

-- In the pure language the parameter slot is filled from the input itself.
def At (q : Form (Fin 3)) (i r : M) :=
  satisfies E q ![if b then a else i,i,r]

def Initial (m r n s : M) :=
  setIncl E m n ∧ (∀ x, E x m → ∀ y, E y m → (graphValue E r x y ↔ graphValue E s x y)) ∧
    ∀ x, E x m → ∀ y, E y n → ¬ E y m → graphValue E s x y

def Laws (q c : Form (Fin 3)) :=
  let F := level E P false b a
  let G := At E b a q
  let R := At E b a c
  (∀ i, isOrdSet E i → ∃! r, G i r) ∧
  (∀ i r, G i r → isOrdSet E i ∧ ∀ m, F i m →
    (∀ w, E w r → ∃ x, E x m ∧ ∃ y, E y m ∧ kuratowski E x y w) ∧
    Well E m (graphValue E r) ∧
    (∀ j n s, E j i → F j n → G j s → Initial E n s m r ∧
      (nextSet E j i → ¬ voidSet E n →
        (∀ x, E x m → ¬ E x n → ∃! p, Least E P b a n s x p) ∧
        ∀ x y p t, E x m → ¬ E x n → E y m → ¬ E y n →
          Least E P b a n s x p → Least E P b a n s y t →
          (graphValue E r x y ↔ Earlier E s p t))) ∧
    (OrdinalRec.limitAt E i → ∀ w, E w r ↔ ∃ j, E j i ∧ ∃ s, G j s ∧ E w s)) ∧
  (∀ x y, R x y ↔ ∃ i r, G i r ∧ graphValue E r x y) ∧
  (∀ i m r, F i m → G i r → ∀ y, E y m → ∀ x, R x y ↔ graphValue E r x y) ∧
  ∀ y, ∃ d, ∀ x, E x d ↔ R x y

def AbsoluteThrough (q : Form (Fin 3)) (S : Set M) [Nonempty S] (a' i : S) :=
  let I := sub E S
  (∀ j : S, E j.val i.val ∨ j = i → ∃ m : S,
    level I P false b a' j m ∧ level E P false b a j.val m.val ∧
    (b = true → ∀ x, E x m.val → (E x a ↔ E x a'.val))) →
  ∀ j : S, E j.val i.val ∨ j = i → ∃ r : S,
    At I b a' q j r ∧ At E b a q j.val r.val

end JointFoundations.FND02.Core.Canonical

open JointFoundations.FND02 JointFoundations.FND02.Core
open JointFoundations.FND02.Core.Canonical JointFoundations.FND02.Core.Absolute
open JointFoundations.FND02.Core.Omega JointFoundations.FND02.Core.Truth JointFoundations.FND02.Codes
namespace Specs.JointFoundations.FND02

def tupleWellOrder_type : Prop :=
  ∀ {M : Type w} [Nonempty M] (E : M → M → Prop), modelsZF E →
    ∀ o, leastInductive E o → ∀ m r, Well E m (graphValue E r) →
    ∀ n, E n o → ∀ d, (∀ t, E t d ↔ finiteSeq E m n t) → Well E d (Lex E r n)

def canonicalOrder_type : Prop :=
  ∃ P : Programs,
    (∀ {M : Type w} [Nonempty M] (E : M → M → Prop), modelsZF E →
      ∀ o, leastInductive E o → ∃ D : Machine E o, D.Laws ∧ D.represents P ∧ D.codeSets) ∧
    ∀ b : Bool, ∃ q c : Form (Fin 3),
      ∀ {M : Type w} [Nonempty M] (E : M → M → Prop), modelsZF E →
      ∀ a, Laws E P b a q c ∧
        ∀ (S : Set M) [Nonempty S], Down E S → modelsZF (sub E S) →
          ∀ a' i, AbsoluteThrough E P b a q S a' i

end Specs.JointFoundations.FND02
