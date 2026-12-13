import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaSlice
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaImages
import Mathlib.AlgebraicGeometry.Restrict

open CategoryTheory Limits AlgebraicGeometry GeoVolumeTwo.Etale GeoVolumeTwo.Etale.Slice
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace GeoVolumeTwo.EtaOpenTransport
variable {X Y : Scheme.{u}}

abbrev E (U : X.Opens) : X.Etale := Scheme.Etale.mk U.ι

abbrev inclusion {U V : X.Opens} (h : U ≤ V) : E U ⟶ E V :=
  MorphismProperty.Over.homMk (X.homOfLE h) (by simp) trivial

abbrev r (X : Scheme.{u}) : E (⊤ : X.Opens) ⟶ identityObject X :=
  MorphismProperty.Over.homMk (⊤ : X.Opens).ι (by simp [identityObject, E]) trivial

def comparison (f : Y ⟶ X) (U : X.Opens) :
    E (f ⁻¹ᵁ U) ≅ (change f).obj (E U) :=
  MorphismProperty.Over.isoMk (isPullback_morphismRestrict f U).isoPullback
    (isPullback_morphismRestrict f U).isoPullback_hom_snd

end GeoVolumeTwo.EtaOpenTransport

open GeoVolumeTwo.EtaOpenTransport
namespace Specs.GeoVolumeTwo.EtaOpenTransport

def jType := ∀ {X Y : Scheme.{u}} (f : Y ⟶ X) (U : X.Opens),
    E (f ⁻¹ᵁ U) ≅ (change f).obj (E U)

def naturality : Prop := ∀ {X Y : Scheme.{u}} (f : Y ⟶ X) {U V : X.Opens} (h : U ≤ V),
    inclusion (f.preimage_mono h) ≫ (comparison f V).hom =
      (comparison f U).hom ≫ (change f).map (inclusion h)

def top : Prop := ∀ {X Y : Scheme.{u}} (f : Y ⟶ X),
    (comparison f ⊤).hom ≫ (change f).map (r X) = r Y ≫ (overIdentity f).inv

def sections : Prop := ∀ {X Y : Scheme.{u}} (f : Y ⟶ X) (U : X.Opens),
    (pullback.fst U.ι f).appTop ≫ (comparison f U).hom.left.appTop ≫ (f ⁻¹ᵁ U).topIso.hom =
      U.topIso.hom ≫ f.app U

end Specs.GeoVolumeTwo.EtaOpenTransport
