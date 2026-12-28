import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.Names

universe w
namespace JointFoundations.FND02.Core.Atomic
open Forcing Names ClassRec Recursion

abbrev Test := Form (Fin 5)
structure Codes where
  member : Test
  inclusion : Test
  equal : Test

variable {M : Type w} (E : M → M → Prop)
abbrev Pred (M : Type w) := M → M → M → Prop

def denseAt (P R : M) (D : M → Prop) (p : M) :=
  ∀ q, E q P → stronger E R q p → ∃ r, E r P ∧ stronger E R r q ∧ D r

def memberStep (P R : M) (F : Pred M) (x y p : M) :=
  denseAt E P R (fun r => ∃ t s, graphValue E y t s ∧ stronger E R r s ∧ F x t r) p

def subStep (P R : M) (F : Pred M) (x y p : M) :=
  ∀ t s, graphValue E x t s → ∀ q, E q P → stronger E R q p → stronger E R q s → F t y q

def both (F : Pred M) (x y p : M) := F x y p ∧ F y x p

def regular (P R : M) (F : Pred M) :=
  ∀ x y, (∃ d, ∀ p, E p d ↔ E p P ∧ F x y p) ∧
    (∀ p q, E p P → E q P → stronger E R q p → F x y p → F x y q) ∧
    ∀ p, E p P → (denseAt E P R (F x y) p ↔ F x y p)

def lowerPair (i j : M) :=
  ∃ a b x y, kuratowski E a b i ∧ kuratowski E x y j ∧
    ((subname E a x ∧ subname E b y) ∨ (subname E a y ∧ subname E b x))

def lookup (G : M → M → Prop) (x y p : M) :=
  ∃ i d, kuratowski E x y i ∧ G i d ∧ E p d

def entry (P R j g p : M) :=
  ∃ x y, kuratowski E x y j ∧
    both (subStep E P R (memberStep E P R (lookup E (graphValue E g)))) x y p

variable [Nonempty M]
def test (T : Test) (P R x y p : M) := satisfies E T ![P,R,x,y,p]

def clauses (C : Codes) (P R : M) :=
  (∀ x y p, test E C.member P R x y p ↔ memberStep E P R (test E C.equal P R) x y p) ∧
  (∀ x y p, test E C.inclusion P R x y p ↔ subStep E P R (test E C.member P R) x y p) ∧
  (∀ x y p, E p P → (test E C.equal P R x y p ↔ both (test E C.inclusion P R) x y p))

def recursion (C : Codes) (D : Rel 2) (B : Rule 2) (P R : M) :=
  let v := ![P,R]
  (∀ i j, edge E ⊤ D v i j ↔ lowerPair E i j) ∧
  setLikeRel E ⊤ D v ∧ wellFoundedSets E ⊤ D v ∧ classTotal E ⊤ D v B ∧
  (∀ j g d, ruleValue E B v j g d ↔ ∀ p, E p d ↔ E p P ∧ entry E P R j g p) ∧
  (∀ a, downward E ⊤ D v a → ∃! f, localSolution E ⊤ D v B a f) ∧
  (∀ a f b g, localSolution E ⊤ D v B a f → localSolution E ⊤ D v B b g →
    ∀ i, E i a → E i b → ∀ d, graphValue E f i d ↔ graphValue E g i d) ∧
  (∀ i, ∃ a, downward E ⊤ D v a ∧ E i a) ∧
  ∀ a f, localSolution E ⊤ D v B a f → ∀ i, E i a → ∀ x y, kuratowski E x y i →
    ∀ d, graphValue E f i d → ∀ p, E p d ↔ test E C.equal P R x y p

end JointFoundations.FND02.Core.Atomic

open JointFoundations.FND02.Core JointFoundations.FND02.Core.Atomic
namespace Specs.JointFoundations.FND02

def atomicForcing_type : Prop :=
  ∃ (C : Atomic.Codes) (D : ClassRec.Rel 2) (B : Recursion.Rule 2),
    ∀ {M : Type w} [Nonempty M] (E : M → M → Prop), modelsZF E →
    ∀ P R, recursion E C D B P R ∧ clauses E C P R ∧
      (Forcing.isPreorder E P R →
        regular E P R (test E C.member P R) ∧ regular E P R (test E C.inclusion P R) ∧
        regular E P R (test E C.equal P R))

end Specs.JointFoundations.FND02
