import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotKan

open CategoryTheory
universe u
namespace GeoVolumeTwo.Mot.MappingLimits.Expected

def limits : Prop :=
  ∀ J : SSet.{u+1}, Small.{u} J.N → ∀ F : J ⟶ Spaces.{u}, ∃ c, IsLimit F c

end GeoVolumeTwo.Mot.MappingLimits.Expected
