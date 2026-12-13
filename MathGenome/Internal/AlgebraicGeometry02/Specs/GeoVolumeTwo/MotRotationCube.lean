import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotRotation

open CategoryTheory
open scoped Simplicial
universe u
namespace GeoVolumeTwo.Mot.Rotation.Expected

def rotationCube : Prop :=
  ∀ {C : SSet.{u}} [C.Quasicategory], FiniteComplete C →
    ∀ z : Vertex C, Rotation.Zero z → ∀ S : C ⟶ C, Suspension z S →
      CategoricalEquivalence S → ∀ R, CofiberRotation z R →
        NaturallyEquivalent (R ≫ R ≫ R) ((ihom Δ[1]).map S)

end GeoVolumeTwo.Mot.Rotation.Expected
