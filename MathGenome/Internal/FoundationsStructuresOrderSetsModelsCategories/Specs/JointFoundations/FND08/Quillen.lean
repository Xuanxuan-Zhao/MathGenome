import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.DerivedAdjunction

open CategoryTheory HomotopicalAlgebra DerivedFormalization.Model

namespace Specs.JointFoundations.FND08.Quillen
universe w v₁ v₂ u₁ u₂

/-- D03-02 for the two D03-01 structures, with a common diagram size. -/
def quillen : Prop :=
  ∀ {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]
    (W Cof Fib : MorphismProperty C) (V Cof' Fib' : MorphismProperty D),
    Models.Axioms.{w,v₁,u₁} C W Cof Fib →
    Models.Axioms.{w,v₂,u₂} D V Cof' Fib' →
    ∃ (m : ModelCategory C) (n : ModelCategory D),
      letI := m
      letI := n
      weakEquivalences C = W ∧ cofibrations C = Cof ∧ fibrations C = Fib ∧
      weakEquivalences D = V ∧ cofibrations D = Cof' ∧ fibrations D = Fib' ∧
      ∃ (c : Replacement C) (d : Replacement D),
        ∀ {L : C ⥤ D} {U : D ⥤ C} (adj : L ⊣ U),
          (IsQuillen adj ↔ fibrations D ≤ (fibrations C).inverseImage U ∧
            trivialFibrations D ≤ (trivialFibrations C).inverseImage U) ∧
          (IsQuillen adj → ∃ t : DerivedAdjunction.Data adj c d,
            t.F.IsEquivalence ↔
              ∀ (A : C) (B : D) [IsCofibrant A] [IsFibrant B] (f : L.obj A ⟶ B),
                V f ↔ W (adj.homEquiv A B f))

end Specs.JointFoundations.FND08.Quillen
