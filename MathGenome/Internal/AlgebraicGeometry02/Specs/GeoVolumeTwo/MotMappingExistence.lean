import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotKan

open CategoryTheory
noncomputable section
universe u
namespace GeoVolumeTwo.Mot.MappingExistence.Expected

def completeSpaces : Prop :=
  (∀ J : SSet.{u+1}, Small.{u} J.N → ∀ f : J ⟶ Spaces.{u}, ∃ c, IsLimit f c) ∧
  HasSmallColimits.{u+1,u} Spaces.{u}

end GeoVolumeTwo.Mot.MappingExistence.Expected
