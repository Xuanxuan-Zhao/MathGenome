import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.Posets
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.Trees

universe w

namespace JointFoundations.FND02.Core

variable {M : Type w} [Nonempty M] (E : M → M → Prop)

/-- The bound on the family is witnessed by an internal injection into k.
The family may be empty. The filter is a set in the same universe. -/
def MAAt (k : M) : Prop :=
  satisfies E (initialOrdinal (0 : Fin 1)) ![k] ∧
  ∀ P R one, Forcing.isForcing E P R one → Forcing.ccc E P R →
    ∀ F, (∀ D, E D F → Forcing.dense E P R D) →
      (∃ f, graphOn E f F ∧ (∀ D i, graphValue E f D i → E i k) ∧
        ∀ D D' i, graphValue E f D i → graphValue E f D' i → D = D') →
      ∃ G, Forcing.isFilter E P R G ∧ ∀ D, E D F → ∃ p, E p G ∧ E p D

/-- Martin's axiom for every cardinal strictly below the continuum. -/
def MA : Prop :=
  ∃ o c, satisfies E (omegaSet (0 : Fin 1)) ![o] ∧
    satisfies E (twoPower (0 : Fin 2) 1) ![o, c] ∧
    ∀ k, E k c → satisfies E (initialOrdinal (0 : Fin 1)) ![k] → MAAt E k

/-- For the strict tree order, an antichain consists of pairwise
incomparable nodes. Both kinds of subsets must be internally countable. -/
def suslinTree (t r : M) : Prop :=
  satisfies E (isTree (0 : Fin 2) 1) ![t, r] ∧
  (∃ h, satisfies E (omegaOne (0 : Fin 1)) ![h] ∧
    satisfies E (treeHeight (0 : Fin 3) 1 2) ![t, r, h]) ∧
  (∀ b, satisfies E (treeChain (0 : Fin 3) 1 2) ![t, r, b] →
    Forcing.atMostCountable E b) ∧
  ∀ a, Omega.incl E a t →
    (∀ x y, E x a → E y a → x ≠ y → ¬ graphValue E r x y) →
    Forcing.atMostCountable E a

end JointFoundations.FND02.Core

namespace Specs.JointFoundations.FND02

def MAAt_type := ∀ {M : Type w} [Nonempty M], (M → M → Prop) → M → Prop
def MA_type := ∀ {M : Type w} [Nonempty M], (M → M → Prop) → Prop
def suslinTree_type := ∀ {M : Type w} [Nonempty M], (M → M → Prop) → M → M → Prop

end Specs.JointFoundations.FND02
