import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotCoherentConeTools

universe u
namespace GeoVolumeTwo.MotCoherentDetection.Expected
open Components Mot.Motivic

def componentSurjectivity : Prop :=
  ∀ (k : Type u) [Field k] (M : Model k) (D : Family k),
    Colimits D → ComponentSurj M D

end GeoVolumeTwo.MotCoherentDetection.Expected
