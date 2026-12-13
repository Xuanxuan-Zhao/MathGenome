import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MOD07Diagram

open AlgebraicGeometry CategoryTheory
universe u

namespace Specs.GeoVolumeTwo.MOD07Effective
open _root_.GeoVolumeTwo _root_.GeoVolumeTwo.Deformations _root_.GeoVolumeTwo.MOD07Descent

def effective : Prop :=
  ∀ {I : Type u} [Preorder I] {k : Type u} [Field k] {A B : ArtinBase k}
    {X : SchemeOverRing k} [Smooth X.hom] [IsProper X.hom] {D : Deformation X B}
    {e : SmallExtension A B} {C : CoverDiagram D I} (P : LocalDiagram e C),
    ∃ L : Lift e D, Nonempty (Realization P L)

end Specs.GeoVolumeTwo.MOD07Effective
