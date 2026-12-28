import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.Models

open CategoryTheory HomotopicalAlgebra

namespace Specs.JointFoundations.FND08
universe v u

/-- Whitehead's criterion in D03-01, using cylinder homotopy, which agrees
with path homotopy on these objects. -/
def bifibrantWhiteheadType : Prop :=
  ∀ {C : Type u} [Category.{v} C] [ModelCategory C] {A B : C}
    [IsCofibrant A] [IsFibrant A] [IsCofibrant B] [IsFibrant B] (f : A ⟶ B),
    weakEquivalences C f ↔
      ∃ g : B ⟶ A, Models.LeftHomotopic (f ≫ g) (𝟙 A) ∧
        Models.LeftHomotopic (g ≫ f) (𝟙 B)

end Specs.JointFoundations.FND08
