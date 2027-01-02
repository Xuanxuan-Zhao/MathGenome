import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.Recursion
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.Relativize

universe u
namespace PC2D1.FND06.AbsoluteTree
open JointFoundations.FND02 JointFoundations.FND02.Core Core.Omega Core.Absolute
open Core.Recursion

/- A is the node set and R the strict extension relation (longer first).
An infinite chain of extensions represents a branch. All three graphs
(relation, sequence, ordinal labelling) are sets of the model. -/
variable {M : Type u} (E : M → M → Prop)

def Branch (A R f : M) : Prop :=
  ∃ o, leastInductive E o ∧ graphOn E f o ∧
    ∀ n, E n o → ∃ m, E m o ∧ nextSet E n m ∧
      ∃ x, E x A ∧ ∃ y, E y A ∧ graphValue E f n x ∧ graphValue E f m y ∧ graphValue E R y x

def Ranking (A R f : M) : Prop :=
  graphOn E f A ∧ ∀ x, E x A → ∀ y, graphValue E f x y →
    isOrdSet E y ∧ ∀ i, E i A → graphValue E R i x → ∀ z, graphValue E f i z → E z y

namespace Expected

def criterion : Prop :=
  ∀ {N : Type u} [Nonempty N] (F : N → N → Prop), SetTheory.models F Core.ZFC →
    ∀ A R, minimalProperty F A R ↔ ¬ ∃ f, Branch F A R f

/-- The lower model can be any transitive class with ZFC interpreted
sentence by sentence. No requirement on how many ordinals it contains. -/
def absolute : Prop :=
  ∀ {N : Type u} [Nonempty N] (F : N → N → Prop), SetTheory.models F Core.ZFC →
    ∀ S : Set N, SetTheory.transitiveModel F S Core.ZFC →
    ∀ A R : S,
      (minimalProperty (sub F S) A R ↔ minimalProperty F A.val R.val) ∧
      ((∃ f, Branch (sub F S) A R f) ↔ ∃ f, Branch F A.val R.val f) ∧
      (∀ f : S, Branch (sub F S) A R f → Branch F A.val R.val f.val) ∧
      (∀ f : S, Ranking (sub F S) A R f → Ranking F A.val R.val f.val)

end Expected
end PC2D1.FND06.AbsoluteTree
