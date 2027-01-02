import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.Homogeneity
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.D02_04

namespace PC2D1.FND06.HomogeneousModels
open JointFoundations.FND02 JointFoundations.FND02.Core JointFoundations.FND02.Core.Omega
open Homogeneity
universe u
variable {A : Type u} [Nonempty A] (E : A → A → Prop)

/-- Coordinates of an ordinary ultrapower in its transitive collapse. -/
def ordinary (I U : A) (M : Set A) (rep : A → A → Prop) : Prop :=
  (∀ g, graphOn E g I ↔ ∃! a, rep g a) ∧
  (∀ g a, rep g a → graphOn E g I) ∧
  (∀ a, a ∈ M ↔ ∃ g, rep g a) ∧
  ∀ {k} (p : TupleForm k) (g : Fin k → A) (a : Fin k → M) (v : A → Fin k → A),
    (∀ l, rep (g l) (a l).val) →
    (∀ i, E i I → ∀ l, graphValue E (g l) i (v i l)) →
    (inside E M p a ↔ Scott.test E I U (fun i => truth E p (v i)))

def construction (ω X γ T η μ : A) : Prop :=
  ∃ (M : A → Set A) (j : A → A → A → A) (f : A) (rep : A → A → A → Prop),
    modelData E ω X γ T η M j f ∧
    (∃ e, voidSet E e ∧ ∀ a, ∃ g, rep e g a ∧ ∀ i y, graphValue E g i y → y = a) ∧
    (∀ x, finiteSeq E X ω x → simultaneous E ω γ μ x → limitWF E ω x M j) ∧
    ∀ n, E n ω → ∀ s, finiteSeq E X n s →
      ∃ I U, (∀ i, E i I ↔ finiteSeq E γ n i) ∧ graphValue E μ s U ∧
        ordinary E I U (M s) (rep s) ∧
        (∃ g a, graphOn E g I ∧ (∀ i, E i I → graphValue E g i i) ∧
          rep s g a ∧ graphValue E f s a) ∧
        ∀ t, word E ω X t → setIncl E s t → ∀ g a, rep s g a →
          ∃ h, rep t h (j s t a) ∧ ∀ i y, graphValue E h i y →
            ∃ r, cut E i n r ∧ graphValue E g r y

def Expected.forward : Prop :=
  ∀ {V : Type u} [Nonempty V] (R : V → V → Prop) (o X γ T η μ : V),
    parameters R o X γ T η → filterData R o X γ T η μ → construction R o X γ T η μ

end PC2D1.FND06.HomogeneousModels
