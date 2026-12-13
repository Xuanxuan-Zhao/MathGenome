import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotSegalDiagrams

open CategoryTheory SSet.HomotopyCategory
universe u

namespace GeoVolumeTwo.Mot.SegalEssentialImage.Expected
open GeoVolumeTwo.MotCategoriesComparison

/-- Every local simplicial space is isomorphic in the homotopy category
to the Γ construction on a small quasicategory. -/
def essentialImage : Prop :=
  ∀ (s : Option ℕ → Relations.Arrow simplicialSpaces.{u}), IsTests s →
    ∀ y : Vertex simplicialSpaces.{u}, Relations.Local (Set.range s) y →
      ∃ (x : Vertex Categories.{u}) (z : Vertex simplicialSpaces.{u}),
        IsGamma (underlying x) z ∧ Nonempty (mk y ≅ mk z)

end GeoVolumeTwo.Mot.SegalEssentialImage.Expected
