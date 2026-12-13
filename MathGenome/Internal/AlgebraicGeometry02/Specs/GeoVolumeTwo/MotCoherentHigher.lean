import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotCoherentConeTools

universe u
namespace GeoVolumeTwo.MotCoherentDetection
open Mot MotSite Mot.Motivic Components

def Expected.higher : Prop :=
  ∀ (k : Type u) [Field k] (M : Model k) (D : Components.Family k),
    Colimits D → ComponentSurj M D → ∀ (E : TestArrow M D) (X : Site k),
      Mot.WeakEquivalence (Filtered.action (atStage E.edge (node X)))

end GeoVolumeTwo.MotCoherentDetection
