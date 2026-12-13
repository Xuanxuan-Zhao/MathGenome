import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotSegalDiagrams

open CategoryTheory MonoidalClosed
universe u
namespace GeoVolumeTwo.Mot.SegalFullyFaithful.Expected
open GeoVolumeTwo.MotCategoriesComparison

def fullyFaithful : Prop :=
  ∃ F : Categories.{u} ⟶ simplicialSpaces.{u},
    (∀ x : Vertex Categories.{u}, IsGamma (underlying x) (F.app _ x)) ∧
    ∀ x y : Vertex Categories.{u},
      ∃ g : mappingSpace x y ⟶ mappingSpace (F.app _ x) (F.app _ y),
        WeakEquivalence g ∧
        uncurry (g ≫ forgetEndpoints _ _) = uncurry (forgetEndpoints x y) ≫ F

end GeoVolumeTwo.Mot.SegalFullyFaithful.Expected
