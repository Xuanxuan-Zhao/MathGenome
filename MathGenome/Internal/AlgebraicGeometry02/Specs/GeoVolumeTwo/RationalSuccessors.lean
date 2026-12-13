import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.RationalBlowup

open AlgebraicGeometry IsLocalRing GeoVolumeTwo
open GeoVolumeTwo.RationalSections
open Specs.SchemeFoundations.BlowupOfIdeal

universe u
namespace Specs.GeoVolumeTwo.RationalSuccessors

/-- Local vanishing in SUR-A11. The closed fibre is closed in the blowup. -/
def result : Prop :=
  ∀ (A : CommRingCat.{u}) [IsNoetherianRing A] [IsLocalRing A] [IsDomain A]
    [IsIntegrallyClosed A] [IsAlgClosed (ResidueField A)],
    ringDimension A = 2 → SurfacePresentation (Spec A) →
    NormalModificationVanishing (Spec A) →
    let B := blowup (Spec A) (center A)
    ∀ z : B.left, B.hom z = closedPoint A → IsClosed ({z} : Set B.left) →
      NormalModificationVanishing (Spec (B.left.presheaf.stalk z))

end Specs.GeoVolumeTwo.RationalSuccessors
