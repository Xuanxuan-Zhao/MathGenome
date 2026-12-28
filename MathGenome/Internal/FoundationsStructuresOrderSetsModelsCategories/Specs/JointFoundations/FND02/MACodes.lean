import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.MADensity
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.MAReduction
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.C06_04
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.SuccessorRegularity

universe w u
open JointFoundations.FND02 JointFoundations.FND02.Core
open JointFoundations.FND02.Core.Forcing JointFoundations.FND02.Core.Names
open JointFoundations.FND02.Core.Iterations

namespace JointFoundations.FND02.Core.MACodes
variable {A : Type w} [Nonempty A] (E : A → A → Prop)
  (C : Atomic.Codes) (N : Names.Codes)

structure Ground (o l k : A) : Prop where
  zf : modelsZF E
  ac : satisfies E choiceAx default
  gch : satisfies E GCH default
  omega : Omega.leastInductive E o
  first : isSuccessorCardinal E o l
  second : isSuccessorCardinal E l k
  valid : ∀ P R, isPreorder E P R → Mixing.valid E C P R
  names : laws E N

def iteration (l a Q S T F : A) :=
  isOrdSet E a ∧ Iterations.inputs E a Q S T ∧ System E C false a Q S T F ∧
    factors E C F Q S T ∧ MADensity.coded E N C F Q T l

/-- Actual set names with a positive antichain for each possible member. -/
def nice (T l i P R X n : A) :=
  isName E P n ∧ ∃ t, isRestriction E T i t ∧
    (∀ z, E z n → ∃ x y p, E x X ∧ check E N t x y ∧ E p P ∧
      MADensity.resolved E N T l p ∧ kuratowski E y p z) ∧
    ∀ x y, E x X → check E N t x y →
      ∃ b, (∀ p, E p b ↔ graphValue E n y p) ∧ antichain E P R b

def listing (T l k i P R X f : A) :=
  graphOn E f k ∧ ∃ L, isRange E f L ∧ injectsInto E L k ∧
    ∀ n, E n L ↔ nice E N T l i P R X n

def replaces (T l i P R X τ p n : A) :=
  nice E N T l i P R X n ∧ Atomic.test E C.equal P R τ n p

def represents (T l i P R X : A) :=
  ∀ p τ t y, E p P → isName E P τ → isRestriction E T i t → check E N t X y →
    Atomic.test E C.inclusion P R τ y p → ∃ n, replaces E C N T l i P R X τ p n

/-- Restrict each condition and change the top used in check names. -/
def descent (T k i X n m : A) :=
  ∃ t s, isRestriction E T k t ∧ isRestriction E T i s ∧
    ∀ x y z, E x X → check E N t x y → check E N s x z →
      (∀ p, graphValue E n y p → ∀ j, E j k → ¬ E j i →
        ∀ v, graphValue E p j v ↔ graphValue E T j v) ∧
      ∀ q, graphValue E m z q ↔ ∃ p, graphValue E n y p ∧ isRestriction E p i q
end JointFoundations.FND02.Core.MACodes

namespace Specs.JointFoundations.FND02.MACodes
open JointFoundations.FND02.Core.MACodes

def stage_type : Prop :=
  ∀ {A : Type w} [Nonempty A] (E : A → A → Prop) C N o l k, Ground E C N o l k →
    ∀ a Q S T F, iteration E C N l a Q S T F →
    ∀ i P R B X, stage E F i P R B → E i k → ccc E P R → injectsInto E X l →
      (∃ f, listing E N T l k i P R X f) ∧ represents E C N T l i P R X

/-- A single space for the tagged codes of all indexed problems works at every stage. -/
def combined_type : Prop :=
  ∀ {A : Type w} [Nonempty A] (E : A → A → Prop) C N o l k, Ground E C N o l k →
  ∀ z u, Omega.voidSet E z → Omega.nextSet E z u →
  ∃ Y X, isProduct E l l Y ∧ isProduct E Y Y X ∧ injectsInto E X l ∧
    (∀ Q S d, Core.Reduction.indexed E l z Q S d →
      ∃ c, Omega.incl E c X ∧ (∀ t, E t c ↔ Core.Reduction.encoded E z u Q S d t) ∧
        ∀ Q' S' d', Core.Reduction.indexed E l z Q' S' d' →
          (∀ t, E t c ↔ Core.Reduction.encoded E z u Q' S' d' t) →
            Q = Q' ∧ S = S' ∧ d = d') ∧
    ∀ a Q S T F, iteration E C N l a Q S T F →
      ∀ i P R B, stage E F i P R B → E i k → ccc E P R →
        (∃ f, listing E N T l k i P R X f) ∧ represents E C N T l i P R X

def bounded_type : Prop :=
  ∀ {A : Type w} [Nonempty A] (E : A → A → Prop) C N o l k, Ground E C N o l k →
    ∀ Q S T F, iteration E C N l k Q S T F →
    ∀ P R B X, stage E F k P R B → ccc E P R → injectsInto E X l →
      represents E C N T l k P R X ∧
      ∀ n, nice E N T l k P R X n →
        ∃ i U V D m, E i k ∧ stage E F i U V D ∧ ccc E U V ∧
          nice E N T l i U V X m ∧ descent E N T k i X n m ∧
          ∀ f, listing E N T l k i U V X f → ∃ j, E j k ∧ graphValue E f j m

def reals_type : Prop :=
  ∀ {A : Type w} [Nonempty A] (E : A → A → Prop) C N o l k, Ground E C N o l k →
    ∀ Q S T F, iteration E C N l k Q S T F →
    ∀ P R B, stage E F k P R B → ccc E P R →
      (∃ f, listing E N T l k k P R o f) ∧ represents E C N T l k P R o

local notation "Vmem" => (fun x y : ZFSet => x ∈ y)
def actual_type : Prop :=
  ∀ N, laws (M := ZFSet.{u}) Vmem N →
  ∀ (M : ZFSet.{u}) [Nonempty ↥M], transSet Vmem M →
  let E := inner Vmem M
  ∀ C o l k, Ground E C N o l k →
  ∀ Q S T F, iteration E C N l k Q S T F →
  ∀ P R B, stage E F k P R B → ccc E P R →
  ∀ G, isGeneric Vmem M P.val R.val G →
  ∀ X τ : ↥M, injectsInto E X l → isName E P τ →
  ∀ a, val Vmem N G τ.val a → a ⊆ X.val →
    ∃ n : ↥M, nice E N T l k P R X n ∧ val Vmem N G n.val a ∧
      ∃ i U V D m : ↥M, E i k ∧ stage E F i U V D ∧ ccc E U V ∧
        nice E N T l i U V X m ∧ descent E N T k i X n m ∧
        ∃ H, isGeneric Vmem M U.val V.val H ∧
          (∀ q : ↥M, q.val ∈ H ↔ ∃ p : ↥M, p.val ∈ G ∧ isRestriction E p i q) ∧
          val Vmem N H m.val a

def local_type := MADensity.local_type.{w}
end Specs.JointFoundations.FND02.MACodes
