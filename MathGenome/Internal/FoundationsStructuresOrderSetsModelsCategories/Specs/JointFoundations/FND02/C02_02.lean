import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.OrdinalOrder
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.C01_03

universe w
namespace JointFoundations.FND02.Core.OrdinalRec
open ClassRec Omega Recursion
variable {M : Type w} [Nonempty M] (E : M → M → Prop) {k : ℕ}
  (p : Rule k) (v : Fin k → M)

def total := ∀ x, isOrdSet E x → ∀ g, graphOn E g x → ∃! y, ruleValue E p v x g y

def onOrd (F : M → M → Prop) :=
  (∀ x y, F x y → isOrdSet E x) ∧
  ∀ x, isOrdSet E x → (∃! y, F x y) ∧
    ∃ g, graphOn E g x ∧ (∀ t, E t x → ∀ z, graphValue E g t z ↔ F t z) ∧
      ∃ y, F x y ∧ ruleValue E p v x g y

def onSegment (a f : M) := graphOn E f a ∧
  ∀ x, E x a → ∃ g, isRestriction E f x g ∧ ∃ y, graphValue E f x y ∧ ruleValue E p v x g y

def limitAt (x : M) := ¬ voidSet E x ∧ ¬ ∃ t, nextSet E t x

def byCasesRule (s l : Rule k) (a x g y : M) :=
  (voidSet E x → y = a) ∧
  (∀ t, nextSet E t x → ∀ z, graphValue E g t z → ruleValue E s v t z y) ∧
  (limitAt E x → ruleValue E l v x g y)

end JointFoundations.FND02.Core.OrdinalRec

open JointFoundations.FND02 JointFoundations.FND02.Core
open JointFoundations.FND02.Core.ClassRec JointFoundations.FND02.Core.Recursion
open JointFoundations.FND02.Core.OrdinalRec
namespace Specs.JointFoundations.FND02

def transfiniteInduction_type : Prop :=
  ∀ {M : Type w} [Nonempty M] (E : M → M → Prop), modelsZF E → ∀ c : ClassCode M,
  (∀ x, isOrdSet E x → (∀ t, E t x → t ∈ classSet E c) → x ∈ classSet E c) →
  ∀ x, isOrdSet E x → x ∈ classSet E c

def transfiniteRecursion_type : Prop := ∀ {k} (p : Rule k),
  ∃ q : Rel k, ∀ {M : Type w} [Nonempty M] (E : M → M → Prop), modelsZF E →
  ∀ v : Fin k → M, total E p v →
  onOrd E p v (instanceRel E q v) ∧
  (∀ a, isOrdSet E a → ∃! f, onSegment E p v a f) ∧
  (∀ a, isOrdSet E a → ∀ f, onSegment E p v a f → ∀ x y,
    graphValue E f x y ↔ E x a ∧ instanceRel E q v x y) ∧
  ∀ {l} (r : Rel l) (u : Fin l → M), onOrd E p v (instanceRel E r u) →
    ∀ x y, instanceRel E r u x y ↔ instanceRel E q v x y

-- Compile three separate clauses to one rule, adding the initial value as parameter zero.
def ordinalCaseRule_type : Prop := ∀ {k} (s l : Rule k), ∃ p : Rule (k+1),
  ∀ {M : Type w} [Nonempty M] (E : M → M → Prop), modelsZF E →
  ∀ (v : Fin k → M) (a : M),
  (∀ x g y, ruleValue E p (Fin.cons a v) x g y ↔ byCasesRule E v s l a x g y) ∧
  ((∀ t, isOrdSet E t → ∀ z, ∃! y, ruleValue E s v t z y) →
   (∀ x, isOrdSet E x → limitAt E x → ∀ g, graphOn E g x → ∃! y, ruleValue E l v x g y) →
   total E p (Fin.cons a v))

def ordinalSegmentSup_type : Prop :=
  ∀ {M : Type w} [Nonempty M] (E : M → M → Prop), modelsZF E →
  ∀ {k} (q : Rel k) (v : Fin k → M) (a : M), isOrdSet E a →
  (∀ x, E x a → ∃! y, instanceRel E q v x y) →
  (∀ x, E x a → ∀ y, instanceRel E q v x y → isOrdSet E y) →
  ∃ u, isOrdSet E u ∧
    (∀ x, E x a → ∀ y, instanceRel E q v x y → E y u ∨ y = u) ∧
    ∀ b, isOrdSet E b → (∀ x, E x a → ∀ y, instanceRel E q v x y → E y b ∨ y = b) →
      E u b ∨ u = b

end Specs.JointFoundations.FND02
