import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaAffineEfface

open CategoryTheory Limits AlgebraicGeometry GeoVolumeTwo.Etale GeoVolumeTwo.Continuity
open GeoVolumeTwo.Etale.Slice
universe u
attribute [local instance] HasDerivedCategory.standard
namespace Specs.GeoVolumeTwo.ETAA06

/-- Both bounds hold for any finite commutative coefficient ring, including
every finite prime field. -/
def affine : Prop :=
  ∀ (R : Type u) [CommRing R] [Finite R] {Z X : Scheme.{u}} [IsAffine Z] [IsAffine X]
    (i : Z ⟶ X) [IsClosedImmersion i] (I : ModSheaf X R) [Injective I]
    (q : ℕ), 0 < q →
    IsZero (groupAt ((inverseImage (ModuleCat.{u} R) i).obj I) (identityObject Z) q)

def twoOpens : Prop :=
  ∀ (R : Type u) [CommRing R] [Finite R] {Z X : Scheme.{u}}
    (i : Z ⟶ X) [IsClosedImmersion i] (U V : X.Opens),
    IsAffineOpen U → IsAffineOpen V → IsAffineOpen (U ⊓ V) → U ⊔ V = ⊤ →
    ∀ (I : ModSheaf X R) [Injective I] (q : ℕ), 1 < q →
    IsZero (groupAt ((inverseImage (ModuleCat.{u} R) i).obj I) (identityObject Z) q)

end Specs.GeoVolumeTwo.ETAA06
