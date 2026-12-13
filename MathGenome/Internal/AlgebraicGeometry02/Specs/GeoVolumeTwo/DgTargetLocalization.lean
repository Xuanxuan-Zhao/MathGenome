import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.DgCotensor
universe u v
open CategoryTheory DerivedFormalization.Affine
open Specs.DerivedFormalization.Affine
open Specs.GeoVolumeTwo.DgModels Specs.GeoVolumeTwo.DAG01 Specs.GeoVolumeTwo.DgCotangent
open private represented from MathGenome.Internal.HomologicalAlgebraDeepening.DerivedFormalization.Affine.DerivedTensor

namespace Specs.GeoVolumeTwo.DgTargetLocalization
def TargetLocalization : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (A B C : Type v)
    [CommRing A] [CommRing B] [CommRing C] [Algebra k A] [Algebra k B] [Algebra k C]
    [Algebra A B] [Algebra A C] [Algebra B C] [IsScalarTower k A B]
    [IsScalarTower k A C] [IsScalarTower k B C] [IsScalarTower A B C]
    (S : Submonoid B) [IsLocalization S C]
    (R : SemifreeResolution (stalkMap k A B)) (T : SemifreeResolution (stalkMap k A C)),
    Nonempty ((DerivedTensor.derivedExtension (stalkMap k B C)).obj
      (represented (cotangent R)) ≅ represented (cotangent T))
end Specs.GeoVolumeTwo.DgTargetLocalization
