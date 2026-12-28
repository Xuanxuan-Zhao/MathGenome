import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.Filters
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.C01_05

universe w
namespace JointFoundations.FND02.Core.Scott
open ClassRec
variable {M : Type w} (E : M → M → Prop) (I U : M)

def test (P : M → Prop) := ∃ a, E a U ∧ ∀ i, E i a ↔ E i I ∧ P i

def agree (f g i : M) := ∃ x, graphValue E f i x ∧ graphValue E g i x
def belongs (f g i : M) :=
  ∃ x y, graphValue E f i x ∧ graphValue E g i y ∧ E x y

def equivFn (f g : M) := graphOn E g I ∧ test E I U (agree E f g)

def representative (R : M → M → Prop) (f A : M) :=
  graphOn E f I ∧ ∃ z,
    (∃ g, equivFn E I U f g ∧ R g z) ∧
    (∀ t, E t z → ¬ ∃ g, equivFn E I U f g ∧ R g t) ∧
    ∀ g, E g A ↔ equivFn E I U f g ∧ R g z

def params (a b : M) : Fin 2 → M := fun i => if i = 0 then a else b

variable [Nonempty M]
def laws (R : M → M → Prop) (S T : M → M → Prop) :=
  (∀ f A, S f A ↔ representative E I U R f A) ∧
  (∀ f, graphOn E f I → ∃! A, S f A) ∧
  (∀ f A, S f A → ∃ g, E g A) ∧
  (∀ A B, T A B ↔ ∃ f g, S f A ∧ S g B ∧ test E I U (belongs E f g)) ∧
  (∀ f g A B, S f A → S g B →
    (A = B ↔ test E I U (agree E f g)) ∧
    (T A B ↔ test E I U (belongs E f g))) ∧
  ∀ g B, S g B → ∃ b, ∀ A, E A b ↔ T A B

end JointFoundations.FND02.Core.Scott

open JointFoundations.FND02.Core JointFoundations.FND02.Core.ClassRec
namespace Specs.JointFoundations.FND02

def scottRepresentatives_type : Prop :=
  ∃ (r : Rel 0) (s t : Rel 2), ∀ {M : Type w} [Nonempty M] (E : M → M → Prop),
    modelsZF E → Rank.ranks E (instanceRel E r Fin.elim0) ∧
    ∀ I U, powerUltrafilter E I U →
      Scott.laws E I U (instanceRel E r Fin.elim0)
        (instanceRel E s (Scott.params I U)) (instanceRel E t (Scott.params I U))

end Specs.JointFoundations.FND02
