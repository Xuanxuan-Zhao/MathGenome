import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.SurfaceModels
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.ModelVanishing
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.Blowup

open AlgebraicGeometry CategoryTheory IsLocalRing GeoVolumeTwo
open Specs.SchemeFoundations.BlowupOfIdeal
open Specs.SchemeFoundations.IntegralSchemeNormalization
open Specs.SchemeFoundations.SmoothCenterBlowupCharts (idealModule)
universe u
noncomputable section
namespace GeoVolumeTwo.RationalSections

abbrev center (A : CommRingCat.{u}) [IsLocalRing A] : (Spec A).IdealSheafData :=
  Scheme.IdealSheafData.ofIdealTop ((maximalIdeal A).map (Scheme.ΓSpecIso A).inv.hom)

def Sections {A : CommRingCat.{u}} [IsLocalRing A] {Y : Scheme.{u}} (p : Y ⟶ Spec A) : Prop :=
  IsIso p.appTop ∧ ∀ n : ℕ,
    powerSections (imageIdeal (center A) p) ⊤ n =
      (maximalIdeal A ^ n).map ((Scheme.ΓSpecIso A).inv ≫ p.appTop).hom ∧
    Subsingleton ((cohomology (X := Y) ⊤ 1).obj
      (idealModule (imageIdeal (center A) p ^ n)))

end GeoVolumeTwo.RationalSections

open GeoVolumeTwo.RationalSections
namespace Specs.GeoVolumeTwo.RationalSections

def normalizedBlowup : Prop :=
  ∀ (A : CommRingCat.{u}) [IsNoetherianRing A] [IsLocalRing A] [IsDomain A]
    [IsIntegrallyClosed A] [IsAlgClosed (ResidueField A)],
    ringDimension A = 2 → SurfacePresentation (Spec A) →
    NormalModificationVanishing (Spec A) →
    let B := blowup (Spec A) (center A)
    ∃ _ : IsIntegral B.left,
      let p := fromNormalization B.left ≫ B.hom
      IsFinite (fromNormalization B.left) ∧ IsNormalModification p ∧
      ClassicallyProjective p ∧ Sections p

end Specs.GeoVolumeTwo.RationalSections
