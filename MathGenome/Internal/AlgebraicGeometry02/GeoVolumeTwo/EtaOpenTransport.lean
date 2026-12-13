import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaOpenTransport

open CategoryTheory Limits AlgebraicGeometry GeoVolumeTwo.Etale GeoVolumeTwo.Etale.Slice
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace GeoVolumeTwo.EtaOpenTransport
variable {X Y : Scheme.{u}}

/-- The inverse image of an open as an object of the small étale site. -/
abbrev j (f : Y ⟶ X) (U : X.Opens) :
    E (f ⁻¹ᵁ U) ≅ (change f).obj (E U) := comparison f U

private lemma uniqueOver {A B : Y.Etale} (h : Mono B.hom) (a b : A ⟶ B) : a = b := by
  apply MorphismProperty.Over.Hom.ext
  apply (cancel_mono B.hom).mp
  exact (MorphismProperty.Over.w a).trans (MorphismProperty.Over.w b).symm

theorem naturality (f : Y ⟶ X) {U V : X.Opens} (h : U ≤ V) :
    inclusion (f.preimage_mono h) ≫ (j f V).hom =
      (j f U).hom ≫ (change f).map (inclusion h) := by
  apply uniqueOver
  change Mono (pullback.snd V.ι f)
  infer_instance

theorem top (f : Y ⟶ X) :
    (j f ⊤).hom ≫ (change f).map (r X) = r Y ≫ (overIdentity f).inv := by
  apply uniqueOver
  change Mono (pullback.snd (𝟙 X) f)
  infer_instance

theorem sections (f : Y ⟶ X) (U : X.Opens) :
    (pullback.fst U.ι f).appTop ≫ (j f U).hom.left.appTop ≫ (f ⁻¹ᵁ U).topIso.hom =
      U.topIso.hom ≫ f.app U := by
  have hp : (j f U).hom.left ≫ pullback.fst U.ι f = f.resLE U (f ⁻¹ᵁ U) le_rfl := by
    rw [Scheme.Hom.resLE_eq_morphismRestrict]
    exact (isPullback_morphismRestrict f U).isoPullback_hom_fst
  rw [← Category.assoc, ← Scheme.Hom.comp_appTop, hp, Scheme.Hom.appTop,
    Scheme.Hom.resLE_app_top, Scheme.Hom.appLE_eq_app]
  simp

end GeoVolumeTwo.EtaOpenTransport
