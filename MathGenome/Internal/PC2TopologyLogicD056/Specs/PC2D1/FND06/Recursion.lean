import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.SetTheory
import Mathlib.SetTheory.Ordinal.Rank

universe u
namespace PC2D1.FND06.Recursion.Expected
open JointFoundations.FND02 JointFoundations.FND02.Core
open JointFoundations.FND02.Core.Recursion

-- Rule assignments in these signatures read output, history, node, parameters.
def setAndClosure : Prop := Specs.JointFoundations.FND02.closureAndSetRecursion_type.{u}
def classes : Prop := Specs.JointFoundations.FND02.classRecursion_type.{u}
def ordinals : Prop := Specs.JointFoundations.FND02.transfiniteRecursion_type.{u}
def casesRule : Prop := Specs.JointFoundations.FND02.ordinalCaseRule_type.{u}

/-- For trees take A to be the nodes and R to place extensions before prefixes.
The membership equation describes the union of all predecessor successors. -/
def treeRank : Prop :=
  ∀ {M : Type u} [Nonempty M] (E : M → M → Prop), SetTheory.models E Core.ZF →
  ∀ A R, minimalProperty E A R →
    ∃ f, graphOn E f A ∧ ∀ x, E x A → ∀ y, graphValue E f x y →
      isOrdSet E y ∧
      (∀ t, E t y ↔ ∃ i, E i A ∧ graphValue E R i x ∧
        ∃ z, graphValue E f i z ∧ (E t z ∨ t = z)) ∧
      ∀ i, E i A → graphValue E R i x → ∀ z, graphValue E f i z → E z y

def externalRank : Prop :=
  ∀ {α : Type u} (r : α → α → Prop), WellFounded r →
    ∃ f : α → Ordinal.{u}, (∀ x, f x = ⨆ i : {i // r i x}, Order.succ (f i)) ∧
      ∀ i x, r i x → f i < f x

end PC2D1.FND06.Recursion.Expected
