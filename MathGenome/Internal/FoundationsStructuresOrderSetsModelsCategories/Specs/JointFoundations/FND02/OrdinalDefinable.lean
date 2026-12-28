import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.C05_01

universe w
namespace JointFoundations.FND02.Core.OD
open Omega Truth Codes ClassRec
variable {M : Type w} (E : M → M → Prop)

structure Description (M : Type w) where
  stage : M
  formula : M
  len : M
  params : M

def pack (d : Description M) (p : M) :=
  ∃ a b, kuratowski E d.stage d.formula a ∧ kuratowski E d.len d.params b ∧
    kuratowski E a b p

def agree (i f g : M) :=
  ∀ j, E j i → ∀ x, graphValue E f j x → graphValue E g j x

def lex (n f g : M) :=
  ∃ i, E i n ∧ agree E i f g ∧
    ∃ a b, graphValue E f i a ∧ graphValue E g i b ∧ E a b

def earlier (d e : Description M) :=
  E d.stage e.stage ∨ d.stage = e.stage ∧
    (E d.formula e.formula ∨ d.formula = e.formula ∧
      (E d.len e.len ∨ d.len = e.len ∧ lex E d.len d.params e.params))

variable [Nonempty M]
def definedFrom (A : M → Prop) (x : M) :=
  ∃ (k : ℕ) (p : Dom k) (v : Fin k → M), (∀ i, A (v i)) ∧
    ∀ y, satisfies E p (fun i => i.elim y v) ↔ y = x

def solution (P : Programs) (o m e c n f y : M) :=
  E y m ∧ ∃ s, finiteSeq E m o s ∧ agree E n f s ∧ graphValue E s n y ∧
    TrueAt E P false m e m c s

def admissible {o : M} (D : Machine E o) (V : M → M → Prop) (d : Description M) :=
  ∃ (c n : Num E o), d.formula = c.val ∧ d.len = n.val ∧
    D.accepts false D.ops.zero c ∧ ¬ E (D.ops.succ n).val (width D c).val ∧
    ∃ m, V d.stage m ∧ finiteSeq E m d.len d.params ∧
      ∀ i a, graphValue E d.params i a → isOrdSet E a

def describes {o : M} (D : Machine E o) (P : Programs) (V : M → M → Prop)
    (d : Description M) (x : M) :=
  admissible E D V d ∧ ∃ m e, V d.stage m ∧ membershipGraph E m e ∧
    ∀ y, solution E P o m e d.formula d.len d.params y ↔ y = x

def best (R : Description M → M → Prop) (d : Description M) (x : M) :=
  R d x ∧ ∀ e, R e x → ¬ earlier E e d

def wellOrderOn (A : M → Prop) (r : M → M → Prop) :=
  (∀ x y, r x y → A x ∧ A y) ∧
  (∀ x, ¬ r x x) ∧ (∀ x y z, r x y → r y z → r x z) ∧
  (∀ x y, A x → A y → x = y ∨ r x y ∨ r y x) ∧
  (∀ b, (∀ x, E x b → A x) → (∃ x, E x b) → ∃ x, E x b ∧ ∀ y, E y b → ¬ r y x) ∧
  ∀ x, A x → ∃ b, ∀ y, E y b ↔ r y x

def presentation {o : M} (D : Machine E o) (P : Programs) (V : M → M → Prop)
    (A : M → Prop) (r : M → M → Prop) (decode : TupleForm 4) :=
  let R := describes E D P V
  let B := admissible E D V
  (∀ d, B d → ∃ b, ∀ p, E p b ↔ ∃ e, B e ∧ earlier E e d ∧ pack E e p) ∧
  (∀ a, isOrdSet E a → ∃ b, ∀ p, E p b ↔ ∃ d, B d ∧ d.stage = a ∧ pack E d p) ∧
  wellOrderOn E (fun p => ∃ d, B d ∧ pack E d p)
    (fun p q => ∃ d e, B d ∧ B e ∧ pack E d p ∧ pack E e q ∧ earlier E d e) ∧
  (∀ x, A x ↔ ∃ d, R d x) ∧
  (∀ x, A x → ∃! d, best E R d x) ∧
  (∀ x y, r x y ↔ ∃ d e, best E R d x ∧ best E R e y ∧ earlier E d e) ∧
  wellOrderOn E A r ∧
  (∀ d x, R d x → ∃ a, isOrdSet E a ∧ isOrdSet E d.stage ∧ isOrdSet E d.formula ∧
    ∀ y, satisfies E decode ![y,d.stage,d.formula,a] ↔ y = x) ∧
  (∀ x, A x ↔ definedFrom E (isOrdSet E) x) ∧
  ∀ x, definedFrom E A x → A x
end JointFoundations.FND02.Core.OD

open JointFoundations.FND02 JointFoundations.FND02.Core JointFoundations.FND02.Codes
open JointFoundations.FND02.Core.Omega JointFoundations.FND02.Core.ClassRec
namespace Specs.JointFoundations.FND02
def ordinalDefinable_type : Prop :=
  ∃ (P : Truth.Programs) (rank V : Rel 0) (od : Dom 0) (lt : Rel 0) (decode : TupleForm 4),
  ∀ {M : Type w} [Nonempty M] (E : M → M → Prop), modelsZF E →
  hierarchy E (instanceRel E rank Fin.elim0) (instanceRel E V Fin.elim0) ∧
  ∀ o, leastInductive E o → ∃ D : Machine E o, D.Laws ∧ D.represents P ∧
    OD.presentation E D P (instanceRel E V Fin.elim0) (point E od Fin.elim0)
      (instanceRel E lt Fin.elim0) decode
end Specs.JointFoundations.FND02
