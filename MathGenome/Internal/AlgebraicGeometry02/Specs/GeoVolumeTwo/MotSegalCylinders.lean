import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotSegalResolution

open CategoryTheory
universe u
namespace GeoVolumeTwo.MotSegalLocality.Expected

def cylinders : Prop :=
  ∀ (A B : SSet.{u}) (i : A ⟶ B) [Mono i], Assembly.Cylinders i

end GeoVolumeTwo.MotSegalLocality.Expected
