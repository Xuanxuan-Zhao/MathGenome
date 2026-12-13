import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotRotation

open CategoryTheory
universe u
namespace GeoVolumeTwo.Mot.Rotation

def Expected.rotationInverse : Prop :=
  ∀ {C : SSet.{u}} [C.Quasicategory], FiniteComplete C →
    ∀ (z : Vertex C), Zero z → ∀ S : C ⟶ C, Suspension z S →
    CategoricalEquivalence S → ∀ R F : Arr C ⟶ Arr C,
    CofiberRotation z R → FiberRotation z F → CategoricalEquivalence R →
    NaturallyEquivalent (F ≫ R) (𝟙 _)

end GeoVolumeTwo.Mot.Rotation
