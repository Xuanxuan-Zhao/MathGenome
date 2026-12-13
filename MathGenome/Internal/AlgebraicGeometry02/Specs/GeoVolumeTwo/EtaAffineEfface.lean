import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.ETAA08

open CategoryTheory Limits AlgebraicGeometry GeoVolumeTwo.Etale GeoVolumeTwo.Continuity GeoVolumeTwo.Etale.Slice
universe u
attribute [local instance] HasDerivedCategory.standard
namespace Specs.GeoVolumeTwo.EtaAffineEfface

def vanishing : Prop :=
  ∀ (R : Type u) [CommRing R] [Finite R] {Z X : Scheme.{u}} [IsAffine Z] [IsAffine X]
    (i : Z ⟶ X) [IsClosedImmersion i] (I : ModSheaf X R) [Injective I]
    (n : ℕ), 0 < n →
    IsZero (groupAt ((inverseImage (ModuleCat.{u} R) i).obj I) (identityObject Z) n)

end Specs.GeoVolumeTwo.EtaAffineEfface
