import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.SchematicClosure
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ClosedSubschemes
import Mathlib.Topology.Sheaves.Stalks

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite Topology TopologicalSpace

universe u

namespace SchemeFoundations.SchematicClosure

noncomputable section

theorem immersion_quasiCompact : Specs.SchemeFoundations.SchematicClosure.immersion_quasiCompact.{u} := by
  intro W Y j _ _
  let : NoetherianSpace W := j.isEmbedding.isInducing.noetherianSpace
  infer_instance

theorem closure_factorization : Specs.SchemeFoundations.SchematicClosure.closure_factorization.{u} := by
  intro W Y j _ _
  let : QuasiCompact j := immersion_quasiCompact j
  exact ⟨inferInstance, inferInstance, j.toImage_imageι⟩

theorem schematically_dense : Specs.SchemeFoundations.SchematicClosure.schematically_dense.{u} := by
  intro W Y j _ V
  exact TopCat.Presheaf.app_injective_of_stalkFunctor_map_injective
    (F := j.image.sheaf) j.toImage.c V fun x _ => j.stalkFunctor_toImage_injective x

set_option backward.isDefEq.respectTransparency false in
theorem kernel_on_opens : Specs.SchemeFoundations.SchematicClosure.kernel_on_opens.{u} := by
  intro W Y j _ U
  have hquot := (ClosedSubschemes.structure_sheaf_quotient j.imageι).1 U
  change RingHom.ker (j.imageι.app U).hom = _ at hquot
  rw [Scheme.Hom.imageι, Scheme.IdealSheafData.ker_subschemeι] at hquot
  have hcomp := Scheme.Hom.congr_app j.toImage_imageι.symm U
  rw [hcomp, CommRingCat.hom_comp,
    RingHom.ker_comp_of_injective _ (ConcreteCategory.bijective_of_isIso _).1,
    Scheme.Hom.comp_app, CommRingCat.hom_comp,
    RingHom.ker_comp_of_injective _ (schematically_dense j _)]
  exact hquot

theorem closure_range : Specs.SchemeFoundations.SchematicClosure.closure_range.{u} := by
  intro W Y j _
  rw [Scheme.Hom.imageι, Scheme.IdealSheafData.range_subschemeι, j.support_ker]

theorem closure_surjective_of_dense :
    Specs.SchemeFoundations.SchematicClosure.closure_surjective_of_dense.{u} := by
  intro W Y j _ hj
  rw [← Set.range_eq_univ, closure_range j, hj.closure_eq]

theorem closure_restrict : Specs.SchemeFoundations.SchematicClosure.closure_restrict.{u} := by
  intro W Y j _ U
  have hk : (j.imageι ∣_ U).ker = (j ∣_ U).imageι.ker := by
    change (j.imageι ∣_ U).ker = (j ∣_ U).ker.subschemeι.ker
    rw [Scheme.IdealSheafData.ker_subschemeι]
    ext V : 2
    rw [Scheme.ker_morphismRestrict_ideal, Scheme.ker_morphismRestrict_ideal,
      Scheme.Hom.imageι, Scheme.IdealSheafData.ker_subschemeι]
  let f := IsClosedImmersion.lift (j.imageι ∣_ U) (j ∣_ U).imageι hk.le
  let : IsIso f := IsClosedImmersion.isIso_lift _ _ hk
  exact ⟨asIso f, IsClosedImmersion.lift_fac _ _ _⟩

theorem closure_restrict_of_closedImmersion :
    Specs.SchemeFoundations.SchematicClosure.closure_restrict_of_closedImmersion.{u} := by
  intro W Y j _ U _
  obtain ⟨e, he⟩ := closure_restrict j U
  exact ⟨asIso (j ∣_ U).toImage ≪≫ e, by
    simp [he]⟩

theorem closure_iso_over_openImmersion :
    Specs.SchemeFoundations.SchematicClosure.closure_iso_over_openImmersion.{u} := by
  intro W Y j _ _
  have hr : j ∣_ j.opensRange = (j ⁻¹ᵁ j.opensRange).ι ≫ j.isoOpensRange.hom := by
    rw [← cancel_mono j.opensRange.ι]
    simp
  have : IsIso (j ⁻¹ᵁ j.opensRange).ι := by
    rw [j.preimage_opensRange, ← W.topIso_hom]
    infer_instance
  have : IsIso (j ∣_ j.opensRange) := by
    rw [hr]
    infer_instance
  obtain ⟨e, he⟩ := closure_restrict_of_closedImmersion j j.opensRange
  rw [← isIso_comp_left_iff e.hom, he]
  infer_instance

/-- The equalizer over the base is the pullback of the separated diagonal.
Its defining ideal is zero if the equalizer contains a schematically dense map. -/
private theorem hom_ext_of_injective_sections {A B T S : Scheme.{u}}
    (i : A ⟶ B) (hi : ∀ V : B.Opens, Function.Injective (i.app V))
    (s : T ⟶ S) [IsSeparated s] (a b : B ⟶ T)
    (hs : a ≫ s = b ≫ s) (h : i ≫ a = i ≫ b) : a = b := by
  let B' : Over S := Over.mk (a ≫ s)
  let T' : Over S := Over.mk s
  let A' : Over S := Over.mk (i ≫ (a ≫ s))
  let a' : B' ⟶ T' := Over.homMk a
  let b' : B' ⟶ T' := Over.homMk b hs.symm
  let i' : A' ⟶ B' := Over.homMk i
  have hi' : i' ≫ a' = i' ≫ b' := by
    ext1
    exact h
  let p := (equalizer.ι a' b').left
  let k := (equalizer.lift i' hi').left
  have hkp : k ≫ p = i := by
    rw [← Over.comp_left, equalizer.lift_ι]
    rfl
  have : IsSeparated T'.hom := ‹IsSeparated s›
  have : IsClosedImmersion p := isClosedImmersion_equalizer_ι_left a' b'
  have hker : i.ker = ⊥ := by
    apply le_antisymm _ bot_le
    intro U
    exact (i.ideal_ker_le U).trans_eq ((RingHom.injective_iff_ker_eq_bot _).mp (hi U.1))
  have hzero : p.ker = ⊥ := by
    apply le_antisymm _ bot_le
    exact (k.le_ker_comp p).trans (hkp ▸ hker.le)
  have : IsIso p := IsClosedImmersion.isIso_iff_ker_eq_bot.mpr hzero
  rw [← cancel_epi p]
  exact congrArg (fun m => m.left) (equalizer.condition a' b')

theorem hom_ext : Specs.SchemeFoundations.SchematicClosure.hom_ext.{u} := by
  intro W Y T S j _ s _ a b hs h
  exact hom_ext_of_injective_sections j.toImage (schematically_dense j) s a b hs h

theorem hom_ext_on_open : Specs.SchemeFoundations.SchematicClosure.hom_ext_on_open.{u} := by
  intro W Y T S j _ V s _ a b hs h
  apply hom_ext_of_injective_sections (j.toImage ∣_ V) _ s a b hs h
  intro U
  rw [morphismRestrict_app]
  exact (ConcreteCategory.bijective_of_isIso
    (W.presheaf.map (eqToHom (image_morphismRestrict_preimage j.toImage V U)).op)).1.comp
      (schematically_dense j (V.ι ''ᵁ U))

end

end SchemeFoundations.SchematicClosure
