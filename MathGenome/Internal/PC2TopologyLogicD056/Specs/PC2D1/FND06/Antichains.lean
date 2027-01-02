import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.ForceTruth
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C06_04

open JointFoundations.FND02 JointFoundations.FND02.Core Core.Forcing Core.Names
open Specs.JointFoundations.FND02 Specs.JointFoundations.FND02.Decisions
open PC2D1.FND06.ForceAtomic
universe u
namespace PC2D1.FND06.Antichains

variable {A : Type (u+1)} [Nonempty A] (E : A → A → Prop)
  (C : Atomic.Codes) (N : Names.Codes)

def picking (φ ψ : TupleForm 3) :=
  ∀ P R o p f a b x ca cb cx, isForcing E P R o → E p P → isName E P f →
    E x a → check E N o a ca → check E N o b cb → check E N o x cx →
    forced E C φ P R f ca cb p →
    ∃ D B, (∀ q, E q D ↔ E q P ∧ stronger E R q p ∧
      ∃ y, E y b ∧ ∃ cy, check E N o y cy ∧ forced E C ψ P R f cx cy q) ∧
      denseBelow E P R D p ∧ setIncl E B D ∧ antichain E P R B ∧
      predenseBelow E P R B p ∧ (ccc E P R → atMostCountable E B)

/-- No sequence can have cofinal range. The ground union u of all possible
values is countable and misses an entire final segment. -/
def boundedSequences :=
  ∀ P R o p f w k cw ck, isForcing E P R o → ccc E P R → E p P → isName E P f →
    Omega.leastInductive E w → isInitial E k → E w k →
    (∀ t, E t k → injectsInto E t w) →
    check E N o w cw → check E N o k ck → forced E C mapping P R f cw ck p →
    ∃ d u, Cover.family E C N valueAt P R o p f w k d u ∧ atMostCountable E u ∧
      (∃ i, E i k ∧ ∀ y, E y u → ¬ (E i y ∨ i = y)) ∧
      ∀ x s cx cs, graphValue E d x s → check E N o x cx → check E N o s cs →
        forced E C Cover.point P R f cx cs p

/-- On the checked ordinals the first initial ordinal above omega remains first.
All members of a checked ordinal are ground ordinals. -/
def preservesFirst :=
  ∀ P R o p w k ck, isForcing E P R o → ccc E P R → E p P →
    Omega.leastInductive E w → isInitial E k → E w k →
    (∀ t, E t k → injectsInto E t w) → check E N o k ck →
    forced E C Ccc.card P R ck ck ck p ∧
      ∀ t ct, E t k → E w t → check E N o t ct →
        forced E C Ccc.card.not P R ct ct ct p

namespace Expected
def setCase : Prop := Ccc.preservation_type.{u}

def groundResults : Prop :=
  ∃ C N, Programs.{u} C ∧
    ∀ (W : Set ZFSet.{u}) [Nonempty W], ForceData.ground W →
      let e := rel W
      laws e N ∧ evaluations e N ∧
      picking e C N belongs equals ∧ picking e C N mapping valueAt ∧
      Nice.construction e C N ∧ Cover.maps e C N ∧ boundedSequences e C N ∧
      preservesFirst e C N ∧ Ccc.decides e C N Ccc.card ∧ Ccc.decides e C N Ccc.cf
end Expected
end PC2D1.FND06.Antichains
