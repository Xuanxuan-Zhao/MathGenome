import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotYonedaFreeReduction

open CategoryTheory
open GeoVolumeTwo.Mot GeoVolumeTwo.MotYonedaFree
universe u

namespace GeoVolumeTwo.MotInverseFiberTest.Expected

def fiberTest : Prop :=
  ∀ {X Y : SSet.{u}} [X.KanComplex] [Y.KanComplex]
    (P : Vertex Y → Prop) (p : X ⟶ (fullPart Y P).toSSet),
    (∀ y : Vertex Y, P y →
      Contractible (paths (p ≫ (fullPart Y P).ι) (SSet.const y))) →
    WeakEquivalence p

end GeoVolumeTwo.MotInverseFiberTest.Expected
