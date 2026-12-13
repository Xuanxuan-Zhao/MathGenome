import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.ModuleData

open AlgebraicGeometry CategoryTheory Scheme.Modules
open SchemeFoundations.LineBundleSpecs (internalHom)
open GeoVolumeTwo

universe u
noncomputable section
namespace Specs.GeoVolumeTwo.EtaPullHom

variable {X Z : Scheme.{u}} (j : X ⟶ Z) (E F : Z.Modules)

abbrev H := internalHom ((pullback j).obj E) ((pullback j).obj F)

structure Family where
  image : ∀ {Y : Scheme.{u}} (q : Y ⟶ X) (r : Y ⟶ Z), q ≫ j = r →
    Γ((pullback q).obj (H j E F), ⊤) ≃ ((pullback r).obj E ⟶ (pullback r).obj F)
  add : ∀ {Y : Scheme.{u}} (q : Y ⟶ X) (r : Y ⟶ Z) (e : q ≫ j = r) s t,
    image q r e (s + t) = image q r e s + image q r e t
  scale : ∀ {Y : Scheme.{u}} (q : Y ⟶ X) (r : Y ⟶ Z) (e : q ≫ j = r)
    (c : Γ(Y, ⊤)) s (V : Y.Opens) v,
    (image q r e (c • s)).app V v =
      Y.presheaf.map (homOfLE (show V ≤ ⊤ from le_top)).op c • (image q r e s).app V v
  natural : ∀ {Y T : Scheme.{u}} (q : Y ⟶ X) (r : Y ⟶ Z) (e : q ≫ j = r)
    (g : T ⟶ Y) (q' : T ⟶ X) (r' : T ⟶ Z) (e' : q' ≫ j = r')
    (hg : g ≫ q = q') (hr : g ≫ r = r') s,
    let C := pullbackComp g r ≪≫ pullbackCongr hr
    let β := (pullbackPushforwardAdjunction g).homEquiv _ _
      ((pullbackComp g q ≪≫ pullbackCongr hg).hom.app (H j E F))
    image q' r' e' (β.app ⊤ s) =
      C.inv.app E ≫ (pullback g).map (image q r e s) ≫ C.hom.app F

def statement : Prop :=
  ∀ {X Z : Scheme.{u}} (j : X ⟶ Z) (E F : Z.Modules),
    IsFiniteLocallyFree E → IsFiniteLocallyFree F → Nonempty (Family j E F)

end Specs.GeoVolumeTwo.EtaPullHom
