import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotMapping

open CategoryTheory MonoidalCategory

universe u
namespace GeoVolumeTwo.Mot.CompactPoint.Expected

def compactPoint : Prop :=
  ∀ t : Vertex Spaces.{u}, Diagram.objectSpace t = 𝟙_ SSet → Compact.{u+1,u} t

end GeoVolumeTwo.Mot.CompactPoint.Expected
