import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.DualTest

open CategoryTheory MonoidalCategory MonoidalClosed
namespace IndexGeometry.TOP05.TwistedDualCriterionSpec
universe v u

def result : Prop :=
  ∀ {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
    [MonoidalClosed C] {X T S I : C} (i : S ⊗ I ≅ 𝟙_ C)
    (c : S ⟶ T ⊗ X) (e : X ⊗ T ⟶ S),
    IsIso (X ◁ c ≫ (α_ _ _ _).inv ≫ e ▷ X) →
    IsIso (c ▷ T ≫ (α_ _ _ _).hom ≫ T ◁ e) →
    IsIso (curry ((α_ X T I).inv ≫ e ▷ I ≫ i.hom) : T ⊗ I ⟶ DualTestSpec.dual X)

end IndexGeometry.TOP05.TwistedDualCriterionSpec
