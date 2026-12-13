import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotRelations
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotYoneda

open CategoryTheory
universe u
namespace GeoVolumeTwo.Mot.CategoriesComparison.Expected

attribute [local instance] uliftCategory

def comparison : Prop :=
  let P := Yoneda.presheaves (nerve (ULift.{u+1} SimplexCategory))
  ∃ s : Option ℕ → Relations.Arrow P,
    ∀ (D : SSet.{u+1}) [D.Quasicategory] (i : D ⟶ P),
      Relations.LocalImage (Set.range s) i →
        ∃ e : Categories.{u} ⟶ D, CategoricalEquivalence e

end GeoVolumeTwo.Mot.CategoriesComparison.Expected
