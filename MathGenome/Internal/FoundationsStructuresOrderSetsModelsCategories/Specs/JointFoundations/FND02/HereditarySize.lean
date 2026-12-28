import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.HLevel
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.SmallUnions
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.C01_05
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.C01_02
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.TransitiveClosure

universe w
namespace JointFoundations.FND02.Core.Hereditary

variable {M : Type w} (E : M → M → Prop)
def small (k x : M) := ∃ l, isCardOf E x l ∧ E l k

def modelsMinus [Nonempty M] :=
  satisfies E extensionalityAx default ∧ satisfies E emptySetAx default ∧
  satisfies E pairingAx default ∧ satisfies E unionAx default ∧
  satisfies E infinityAx default ∧ satisfies E foundationAx default ∧
  satisfies E choiceAx default ∧
  (∀ {n} (p : ClassRec.Dom n), satisfies E (separation p) default) ∧
  (∀ {n} (p : ClassRec.Rel n), satisfies E (replacement p) default) ∧
  ∀ {n} (p : ClassRec.Rel n) (v : Fin n → M) (a : M),
    (∀ x, E x a → ∃ y, instanceRel E p v x y) →
    ∃ b, ∀ x, E x a → ∃ y, E y b ∧ instanceRel E p v x y

def tests (h : M) :=
  let S := {x | E x h}
  (∀ {α : Type} (p : Form α), DeltaZero p → ∀ s : α → S,
    inside E S p s ↔ truth E p (Subtype.val ∘ s)) ∧
  ∀ (d : S) {α : Type} (p : Form α) (s : α → S),
    (∀ i, E (s i).val d.val) →
    let q := translate (mem none (some none)) some p
    inside E S q (fun i => i.elim d s) ↔
      truth E q (fun i => i.elim d.val (Subtype.val ∘ s))

end JointFoundations.FND02.Core.Hereditary

open JointFoundations.FND02 JointFoundations.FND02.Core JointFoundations.FND02.Core.Hereditary
namespace Specs.JointFoundations.FND02

def hereditarySize_type : Prop :=
  ∀ {M : Type w} [Nonempty M] (E : M → M → Prop), modelsZF E →
  satisfies E choiceAx default → ∀ k o, isInitial E k → Omega.leastInductive E o →
  E o k → isCofinality E k k →
  (∀ {α : Type} (s : α → M) (x t : α), s t = k →
    ∀ b, closureGraph E (s x) b → (satisfies E (memHLevel x t) s ↔ small E k b)) ∧
  ∃ h, (∀ {α : Type} (s : α → M) (t z : α), s t = k →
    (satisfies E (hLevel t z) s ↔ s z = h)) ∧
    (∀ x b, closureGraph E x b → (E x h ↔ small E k b)) ∧
    (∀ {n} (p : ClassRec.Rel n) (v : Fin n → M), Rank.ranks E (instanceRel E p v) →
      ∀ x r, E x h → instanceRel E p v x r → E r k) ∧
    transSet E h ∧ (∀ x, small E k x → setIncl E x h → E x h) ∧
    E o h ∧ (∀ hn : Nonempty {x // E x h}, @modelsMinus {x // E x h}
      (fun x y => E x.val y.val) hn) ∧ tests E h
end Specs.JointFoundations.FND02

namespace JointFoundations.FND02.Core.Hereditary
open Codes Truth Omega
variable {M : Type w} {E : M → M → Prop} {o h : M}

-- Same internal arithmetic, reindexed by the identical members of omega in H.
abbrev H (E : M → M → Prop) (h : M) := {x // E x h}
abbrev edge (E : M → M → Prop) (h : M) (x y : H E h) := E x.val y.val
def numbers (t : Core.transSet E h) (oh : E o h) :
    Num E o ≃ Num (edge E h) ⟨o,oh⟩ :=
  ⟨fun x => ⟨⟨x.val,t _ oh _ x.property⟩,x.property⟩,
   fun x => ⟨x.val.val,x.property⟩,fun _ => rfl,fun _ => rfl⟩

def localMachine (t : Core.transSet E h) (oh : E o h) (D : Machine E o) :
    Machine (edge E h) ⟨o,oh⟩ :=
  let f := numbers t oh
  let g := f.symm
  let A := D.ops
  ⟨⟨f A.zero,fun x => f (A.succ (g x)),fun x => f (A.pred (g x)),
    fun x y => f (A.pair (g x) (g y)),fun x => f (A.left (g x)),
    fun x => f (A.right (g x)),fun x y => f (A.max (g x) (g y)),
    fun i j x y => f (A.sel (g i) (g j) (g x) (g y))⟩,
    fun m i j c => f (D.compute m (g i) (g j) (g c))⟩

-- Bound the possible keys, independently of all truth values.
def rowBound (E : M → M → Prop) (k o m : M) :=
  ∃ B, small E k B ∧ ∀ (n c : Num E o) s u z,
    finiteSeq E m o s → finiteSeq E m n.val u → Key E c.val s u z → E z B

def tableTruth (D : Machine E o) (b : Bool) (m e a c s : M) :=
  ∃ r, Graph D b m e a r ∧ Holds E r c s D.ops.zero.val

def tableAgreement (D : Machine E o) (b : Bool) (m e a l f u : M) :=
  ∀ c : Num E o, D.accepts b D.ops.zero c → ∀ s, finiteSeq E m o s →
    (tableTruth D b m e a c.val s ↔ tableTruth D b l f u c.val s)

def levelAt [Nonempty M] (E : M → M → Prop) (k h : M) :=
  ∀ x b, closureGraph E x b → (E x h ↔ small E k b)

-- i=j specializes to changing just the first slot.
def change (E : M → M → Prop) (s i j x y d v : M) :=
  (d = i ∧ v = x) ∨ (d ≠ i ∧ ((d = j ∧ v = y) ∨ (d ≠ j ∧ graphValue E s d v)))

def updated (E : M → M → Prop) (o s i j x y t : M) :=
  graphOn E t o ∧ ∀ d v, graphValue E t d v ↔ E d o ∧ change E s i j x y d v

def matrix [Nonempty M] (E : M → M → Prop) (P : Programs) (o h e c s i j x y : M) :=
  ∃ t, updated E o s i j x y t ∧ TrueAt E P false h e h c t

end JointFoundations.FND02.Core.Hereditary

namespace Specs.JointFoundations.FND02
open JointFoundations.FND02.Codes Truth Omega

def codedSchemes_type : Prop :=
  ∀ {M : Type w} [Nonempty M] (E : M → M → Prop), modelsZF E →
  satisfies E choiceAx default → ∀ k o, isInitial E k → leastInductive E o →
  E o k → isCofinality E k k → ∀ h, levelAt E k h →
  ∀ (D : Machine E o) (P : Programs), D.Laws → D.represents P →
  ∃ e, StructureOK E false h e h ∧
    (∀ x y, E x h → E y h → (graphValue E e x y ↔ E x y)) ∧
    ∀ c : Num E o, D.accepts false D.ops.zero c → ∀ s, finiteSeq E h o s →
    ∀ i j : Num E o,
    (∀ x y, E x h → E y h → ∃ t, updated E o s i.val j.val x y t ∧ finiteSeq E h o t) ∧
    ∀ a, E a h →
    (∃ b, E b h ∧ ∀ x, E x b ↔ E x a ∧ matrix E P o h e c.val s i.val i.val x x) ∧
    let R := matrix E P o h e c.val s i.val j.val
    ((∀ x, E x a → ∃ y, E y h ∧ R x y) →
      ∃ b, E b h ∧ ∀ x, E x a → ∃ y, E y b ∧ R x y) ∧
    ((∀ x, E x a → ∃! y, E y h ∧ R x y) →
      ∃ b, E b h ∧ ∀ y, E y b ↔ E y h ∧ ∃ x, E x a ∧ R x y)

def codedAbsolute_type : Prop :=
  ∀ {M : Type w} [Nonempty M] (E : M → M → Prop), modelsZF E →
  satisfies E choiceAx default → ∀ k o, isInitial E k → leastInductive E o →
  E o k → isCofinality E k k → ∀ h, levelAt E k h →
  ∀ (D : Machine E o) (P : Programs), D.Laws → D.represents P →
  ∃ t : Core.transSet E h, ∃ oh : E o h,
    let A := localMachine t oh D
    ∀ b (m e a : H E h), StructureOK E b m.val e.val a.val → rowBound E k o m.val →
    (∃! r, Graph A b m e a r) ∧
    (∀ c s : H E h, tableTruth A b m e a c s ↔ TrueAt E P b m.val e.val a.val c.val s.val) ∧
    (∀ s, finiteSeq E m.val o s → E s h) ∧
    ∀ l f u : H E h, Truth.Sub E b m.val e.val a.val l.val f.val u.val →
      rowBound E k o l.val →
      (tableAgreement A b m e a l f u ↔
        satisfies E (inclusion P b 0 1 2 3 4 5) ![m.val,e.val,a.val,l.val,f.val,u.val])

end Specs.JointFoundations.FND02
