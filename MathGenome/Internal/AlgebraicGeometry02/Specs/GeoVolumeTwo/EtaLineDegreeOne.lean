import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.ETAA09
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaDerived

open AlgebraicGeometry CategoryTheory Limits IsLocalRing
open GeoVolumeTwo.Etale GeoVolumeTwo.Etale.Derived GeoVolumeTwo.EtaBundleMatrix
universe u

namespace Specs.GeoVolumeTwo.EtaLineDegreeOne
attribute [local instance] HasDerivedCategory.standard
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

def vanishing : Prop :=
  ∀ (A : Type u) [CommRing A] [HenselianLocalRing A] [IsSepClosed (ResidueField A)]
    (ℓ : ℕ) [Fact ℓ.Prime],
    let Z := line (CommRingCat.of A)
    let i := pullback.fst Z.hom (Spec.map (CommRingCat.ofHom (residue A)))
    let R := cyclicCoefficients Z.left ℓ
    ∀ (I : ModSheaf Z.left R) [Injective I],
      IsZero ((H (ModuleCat.{u} R) _ 1).obj ((inverseImage (ModuleCat.{u} R) i).obj I))

end Specs.GeoVolumeTwo.EtaLineDegreeOne
