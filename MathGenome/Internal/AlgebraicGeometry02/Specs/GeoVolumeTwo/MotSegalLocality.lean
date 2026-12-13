import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotSegalDiagrams

universe u
namespace GeoVolumeTwo.Mot.SegalLocality.Expected
open GeoVolumeTwo.MotCategoriesComparison

def locality : Prop :=
  ∀ (s : Option ℕ → Relations.Arrow simplicialSpaces.{u}), IsTests s →
    ∀ (C : SSet.{u}) [C.Quasicategory] (y : Vertex simplicialSpaces.{u}),
      IsGamma C y → Relations.Local (Set.range s) y

end GeoVolumeTwo.Mot.SegalLocality.Expected
