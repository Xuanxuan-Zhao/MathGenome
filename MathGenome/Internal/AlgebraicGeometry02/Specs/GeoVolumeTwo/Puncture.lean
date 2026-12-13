import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.SurfaceModels

open AlgebraicGeometry CategoryTheory GeoVolumeTwo IsLocalRing
open Specs.SchemeFoundations.DerivedSchemeSections

universe u
namespace Specs.GeoVolumeTwo.Puncture

def injective : Prop :=
  ∀ (A : CommRingCat.{u}) [IsLocalRing A] [IsDomain A] [IsNoetherianRing A]
    [IsIntegrallyClosed A] [IsAdicComplete (maximalIdeal A) A] [IsAlgClosed (ResidueField A)],
    ringDimension A = 2 → ringChar (ResidueField A) = ringChar A →
    ∀ {W : Scheme.{u}} (f : W ⟶ Spec A), IsNormalModification f →
    let U : (Spec A).Opens := ⟨{closedPoint A}ᶜ, (isClosed_singleton_closedPoint A).isOpen_compl⟩
    Function.Injective (((restrictionValue (show f ⁻¹ᵁ U ≤ ⊤ from le_top) 1).app
      (SheafOfModules.unit.{u} W.ringCatSheaf)).hom)

end Specs.GeoVolumeTwo.Puncture
