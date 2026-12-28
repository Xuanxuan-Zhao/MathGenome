import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.Elimination

open FirstOrder FirstOrder.Language
universe u v w

namespace Specs.JointFoundations.FND03

def modelComplete_iff_reflectsExistentials_type : Prop :=
  ∀ {L : Language.{u,v}} (T : L.Theory), ModelComplete_value.{u,v,w} T ↔
    ∀ (M N : Theory.ModelType.{u,v,max u v w} T) (f : M ↪[L] N)
      (n m : ℕ) (p : L.Formula (Fin n ⊕ Fin m)), p.IsQF →
      ∀ x : Fin n → M,
        (∃ y : Fin m → N, p.Realize (Sum.elim (f ∘ x) y)) →
        ∃ y : Fin m → M, p.Realize (Sum.elim x y)

end Specs.JointFoundations.FND03
