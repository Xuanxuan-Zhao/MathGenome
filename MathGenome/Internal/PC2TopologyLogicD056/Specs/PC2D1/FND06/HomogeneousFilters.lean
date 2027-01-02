import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.Homogeneity

namespace PC2D1.FND06.HomogeneousFilters
open JointFoundations.FND02.Core JointFoundations.FND02.Core.Omega Homogeneity
universe u

/-- FND06-D01-09d1, converse construction, before imposing the branch test
on the projection. Membership is specified on the whole power set. -/
def Expected.fromModels : Prop :=
  ∀ {A : Type u} [Nonempty A] (E : A → A → Prop) (ω X γ T η : A)
    (M : A → Set A) (j : A → A → A → A) (f : A),
    parameters E ω X γ T η → modelData E ω X γ T η M j f →
    ∃ μ, filterData E ω X γ T η μ ∧
      (∀ e, voidSet E e → ∀ n, E n ω → ∀ s, finiteSeq E X n s →
        ∀ a U, graphValue E f s a → graphValue E μ s U →
          ∀ B, E B U ↔ (∀ t, E t B → finiteSeq E γ n t) ∧ E a (j e s B)) ∧
      ∀ x, finiteSeq E X ω x → limitWF E ω x M j → simultaneous E ω γ μ x

end PC2D1.FND06.HomogeneousFilters
