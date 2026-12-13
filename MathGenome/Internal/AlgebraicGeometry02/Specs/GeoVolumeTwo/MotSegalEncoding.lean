import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotSegalResolution

open CategoryTheory
universe u
namespace GeoVolumeTwo.MotSegalLocality
open MotCategoriesComparison

def Expected.encoding : Prop :=
  ∀ (A B : SSet.{u}) (i : A ⟶ B) [Mono i] (C : SSet.{u}) [C.Quasicategory],
    Assembly.Encoding i (gamma.obj C)

end GeoVolumeTwo.MotSegalLocality
