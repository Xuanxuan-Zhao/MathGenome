import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.Posets
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.C01_05
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.C01_02

universe w
namespace JointFoundations.FND02.Core.Names
open ClassRec Forcing

structure Codes where
  checkF : Rel 1
  genericF : Rel 1
  valF : Rel 1
  rankF : Rel 0
  nameF : Rel 0

variable {M : Type w} (E : M → M → Prop)

def subname (s x : M) := ∃ p, graphValue E x s p

/-- A closed witness contains the entire first-coordinate predecessor closure. -/
def isName (P x : M) := ∃ d, E x d ∧ ∀ t, E t d → ∀ z, E z t →
  ∃ s, E s d ∧ ∃ p, E p P ∧ kuratowski E s p z

def total (F : M → M → Prop) := ∀ x, ∃! y, F x y
def rankLaw (D F : M → M → Prop) := total F ∧ ∀ x r, F x r →
  isOrdSet E r ∧ ∀ t, E t r ↔ ∃ s, D s x ∧ ∃ u, F s u ∧ (E t u ∨ t = u)

variable [Nonempty M] (C : Codes)
def check (o : M) := instanceRel E C.checkF (fun _ => o)
def generic (o : M) := instanceRel E C.genericF (fun _ => o)
def val (G : M) := instanceRel E C.valF (fun _ => G)
def nameRank := instanceRel E C.rankF Fin.elim0
def name := instanceRel E C.nameF Fin.elim0

def laws :=
  (∀ P x, name E C P x ↔ isName E P x) ∧
  (∀ P x, name E C P x ↔ ∀ z, E z x → ∃ s, name E C P s ∧ ∃ p, E p P ∧ kuratowski E s p z) ∧
  (∀ o, total (check E C o) ∧ ∀ x y, check E C o x y → ∀ z,
    E z y ↔ ∃ t, E t x ∧ ∃ s, check E C o t s ∧ kuratowski E s o z) ∧
  (∀ o, total (generic E C o) ∧ ∀ P y, generic E C o P y → ∀ z,
    E z y ↔ ∃ p, E p P ∧ ∃ s, check E C o p s ∧ kuratowski E s p z) ∧
  (∀ G, total (val E C G) ∧ ∀ x y, val E C G x y → ∀ t,
    E t y ↔ ∃ s, (∃ p, E p G ∧ graphValue E x s p) ∧ val E C G s t) ∧
  rankLaw E (subname E) (nameRank E C)

def evaluations :=
  (∀ P o, E o P → ∀ x y, check E C o x y → name E C P y) ∧
  (∀ P o, E o P → ∀ y, generic E C o P y → name E C P y) ∧
  (∀ P R o G, isForcing E P R o → isFilter E P R G →
    (∀ x y, check E C o x y → val E C G y x) ∧
    ∀ y, generic E C o P y → val E C G y G) ∧
  ∀ G x y r, val E C G x y → nameRank E C x r →
    ∀ (q : Rel 0), Rank.ranks E (instanceRel E q Fin.elim0) →
      ∀ a, instanceRel E q Fin.elim0 y a → setIncl E a r ∧
      ∀ b, instanceRel E q Fin.elim0 x b → setIncl E r b

abbrev Elem (W : M) := {x // E x W}
abbrev inner (W : M) (a b : Elem E W) := E a.val b.val

def absolute (W : M) [Nonempty (Elem E W)] :=
  (∀ P x : Elem E W, name (inner E W) C P x ↔ name E C P.val x.val) ∧
  (∀ o x y : Elem E W, check (inner E W) C o x y ↔ check E C o.val x.val y.val) ∧
  (∀ o x y : Elem E W, generic (inner E W) C o x y ↔ generic E C o.val x.val y.val) ∧
  (∀ G x y : Elem E W, val (inner E W) C G x y ↔ val E C G.val x.val y.val) ∧
  ∀ x r : Elem E W, nameRank (inner E W) C x r ↔ nameRank E C x.val r.val

end JointFoundations.FND02.Core.Names

open JointFoundations.FND02 JointFoundations.FND02.Core JointFoundations.FND02.Core.Names
namespace Specs.JointFoundations.FND02

/-- The single standard sentence records all ground uses for finite transfer. -/
def names_type : Prop :=
  ∃ (C : Core.Names.Codes) (support : L.Sentence),
    ∀ {M : Type w} [Nonempty M] (E : M → M → Prop),
    (satisfies E support default ↔ laws E C ∧ ∀ a b, ∃ z, kuratowski E a b z) ∧
    (modelsZF E → laws E C ∧ evaluations E C ∧
      ∀ W, transSet E W → ∀ [Nonempty (Elem E W)],
        satisfies (inner E W) support default → absolute E C W)

end Specs.JointFoundations.FND02
