import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.SkolemHull
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.RankSizes
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.HereditarySize
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.C01_04
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.SuccessorRegularity

universe w
namespace JointFoundations.FND02.Core.Closed
open Omega Truth Hull Hereditary Codes
variable {M : Type w} (E : M → M → Prop)

-- finiteSeq is graphOn with a range constraint. Its length here is any ordinal below k.
def Short (k a f : M) := ∃ i, E i k ∧ finiteSeq E a i f

def ClosedUnder (k a : M) := ∀ f, Short E k a f → E f a

def Result [Nonempty M] {o : M} (D : Machine E o) (P : Programs) (k K p h : M) :=
  ∃ e X r B c,
    StructureOK E false h e h ∧
    (∀ x y, E x h → E y h → (graphValue E e x y ↔ E x y)) ∧
    Elementary D P X h e ∧ isCardOf E X k ∧
    incl E p X ∧ incl E K X ∧ E k X ∧ incl E k X ∧ ClosedUnder E k X ∧
    (∀ x y, graphValue E r x y ↔ E x X ∧ E y X ∧ E x y) ∧
    Collapse.setIso E X r B c ∧ isCardOf E B k ∧
    graphValue E c k k ∧ (∀ x, E x k → graphValue E c x x) ∧
    (∀ x, E x K → graphValue E c x x) ∧ ClosedUnder E k B ∧
    E k B ∧ incl E k B ∧ incl E K B ∧
    ∀ hn : Nonempty {x // E x B}, @modelsMinus {x // E x B} (fun x y => E x.val y.val) hn

def Schemes [Nonempty M] {o : M} (D : Machine E o) (P : Programs) (h : M) :=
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

def CodedResult [Nonempty M] {o : M} (D : Machine E o) (P : Programs) (k K p h : M) :=
  ∃ e X r B c,
    StructureOK E false h e h ∧
    (∀ x y, E x h → E y h → (graphValue E e x y ↔ E x y)) ∧
    Elementary D P X h e ∧ isCardOf E X k ∧
    incl E p X ∧ incl E K X ∧ E k X ∧ incl E k X ∧ ClosedUnder E k X ∧
    (∀ x y, graphValue E r x y ↔ E x X ∧ E y X ∧ E x y) ∧
    Collapse.setIso E X r B c ∧ isCardOf E B k ∧
    graphValue E c k k ∧ (∀ x, E x k → graphValue E c x x) ∧
    (∀ x, E x K → graphValue E c x x) ∧ ClosedUnder E k B ∧
    E k B ∧ incl E k B ∧ incl E K B ∧
    Schemes E D P B ∧
    ∀ hn : Nonempty {x // E x B}, @modelsMinus {x // E x B} (fun x y => E x.val y.val) hn

end JointFoundations.FND02.Core.Closed

open JointFoundations.FND02 JointFoundations.FND02.Core JointFoundations.FND02.Core.Omega
open JointFoundations.FND02.Core.Closed JointFoundations.FND02.Core.ClassRec
open JointFoundations.FND02.Codes JointFoundations.FND02.Core.Truth
namespace Specs.JointFoundations.FND02

def shortPower_type : Prop :=
  ∀ {M : Type w} [Nonempty M] (E : M → M → Prop), modelsZF E →
  satisfies E choiceAx default → ∀ {α : Type} (v : α → M) (i : α),
  satisfies E (stronglyInaccessible i) v →
  ∃ s, (∀ f, E f s ↔ Short E (v i) (v i) f) ∧ isCardOf E s (v i)

def closedHull_type : Prop :=
  ∀ {M : Type w} [Nonempty M] (E : M → M → Prop), modelsZF E →
  satisfies E choiceAx default → ∀ {α : Type} (v : α → M) (i : α),
  satisfies E (stronglyInaccessible i) v →
  ∀ o, leastInductive E o → ∀ (D : Machine E o) (P : Programs), D.Laws → D.represents P →
  ∀ {n} (q : Rel n) (u : Fin n → M) (R : M → M → Prop),
  hierarchy E R (instanceRel E q u) → ∀ K, instanceRel E q u (v i) K →
  ∀ p, injectsInto E p (v i) →
  ∃ b, isOrdSet E b ∧ E (v i) b ∧
    (∀ a, isOrdSet E a → ∃ t, E a t ∧ E b t ∧ isInitial E t ∧ isCofinality E t t) ∧
    ∀ t, E b t → isInitial E t → isCofinality E t t →
    ∃ h, (∀ {β : Type} (s : β → M) (j z : β), s j = t →
      (satisfies E (hLevel j z) s ↔ s z = h)) ∧ Result E D P (v i) K p h

def closedHullCoded_type : Prop :=
  ∀ {M : Type w} [Nonempty M] (E : M → M → Prop), modelsZF E →
  satisfies E choiceAx default → ∀ {α : Type} (v : α → M) (i : α),
  satisfies E (stronglyInaccessible i) v →
  ∀ o, leastInductive E o → ∀ (D : Machine E o) (P : Programs), D.Laws → D.represents P →
  ∀ {n} (q : Rel n) (u : Fin n → M) (R : M → M → Prop),
  hierarchy E R (instanceRel E q u) → ∀ K, instanceRel E q u (v i) K →
  ∀ p, injectsInto E p (v i) →
  ∃ b, isOrdSet E b ∧ E (v i) b ∧
    (∀ a, isOrdSet E a → ∃ t, E a t ∧ E b t ∧ isInitial E t ∧ isCofinality E t t) ∧
    ∀ t, E b t → isInitial E t → isCofinality E t t →
    ∃ h, (∀ {β : Type} (s : β → M) (j z : β), s j = t →
      (satisfies E (hLevel j z) s ↔ s z = h)) ∧ CodedResult E D P (v i) K p h

end Specs.JointFoundations.FND02
