import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotSegalStrictEquivalence

open CategoryTheory SSet.HomotopyCategory
universe u
namespace GeoVolumeTwo.Mot.SegalModel.Expected
open GeoVolumeTwo.MotCategoriesComparison

def rectification : Prop :=
  ∀ (s : Option ℕ → Relations.Arrow simplicialSpaces.{u}), IsTests s →
    ∀ y : Vertex simplicialSpaces.{u}, Relations.Local (Set.range s) y →
      ∃ (S : SSet.{u}ᵒᵖ ⥤ SSet.{u}) (w : Vertex simplicialSpaces.{u}),
        CompleteModel S ∧ Realizes S w ∧ Nonempty (mk y ≅ mk w)

end GeoVolumeTwo.Mot.SegalModel.Expected
