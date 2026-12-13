import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotYonedaInterchange

open CategoryTheory
universe w
namespace GeoVolumeTwo.MotYonedaFree.Interchange.Expected

def assembly : Prop :=
  ∀ {A C E J : SSet.{w}} [C.Quasicategory] [E.Quasicategory]
    (i : A ⟶ C) (p : C ⟶ E), Transport.PointwiseExtension i p →
    ∀ f : J ⟶ C, AssemblyTest (index i f) (diagram i f p) (f ≫ p) (structureEdge i f p)

end GeoVolumeTwo.MotYonedaFree.Interchange.Expected
