import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.FiberProductRestrictions
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.AffineMorphismCriterion
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.AffineFiberProducts

import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.AffineMorphismCriterion
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace SchemeFoundations.FiberProductRestrictions

open Specs.SchemeFoundations.FiberProductRestrictions

private theorem unique_pullback_iso {P X Y S X' Y' : Scheme.{u}}
    {f : X ⟶ S} {g : Y ⟶ S} {p : P ⟶ X} {q : P ⟶ Y} (h : IsPullback p q f g)
    (i : X ⟶ X') (j : Y ⟶ Y') [Mono i] [Mono j] :
    ∃! e : P ≅ pullback f g,
      e.hom ≫ pullback.fst f g ≫ i = p ≫ i ∧
      e.hom ≫ pullback.snd f g ≫ j = q ≫ j := by
  refine ⟨h.isoPullback, ⟨h.isoPullback_hom_fst_assoc i, h.isoPullback_hom_snd_assoc j⟩, ?_⟩
  intro e he
  apply Iso.ext
  apply pullback.hom_ext
  · rw [h.isoPullback_hom_fst, ← cancel_mono i, Category.assoc]
    exact he.1
  · rw [h.isoPullback_hom_snd, ← cancel_mono j, Category.assoc]
    exact he.2

theorem open_fiber_product_conditional : open_fiber_product.{u} := by
  intro X Y S f g U V
  let W := pullback.fst f g ⁻¹ᵁ U ⊓ pullback.snd f g ⁻¹ᵁ V
  let p := (pullback.fst f g).resLE U W inf_le_left
  let q := (pullback.snd f g).resLE V W inf_le_right
  have h : IsPullback p q (f.resLE ⊤ U (by simp)) (g.resLE ⊤ V (by simp)) :=
    Scheme.Hom.isPullback_resLE (IsPullback.of_hasPullback f g)
      (US := ⊤) (by simp) (by simp) (UY := W) rfl
  have h' : IsPullback p q (U.ι ≫ f) (V.ι ≫ g) :=
    h.of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _) S.topIso
      (by simp) (by simp)
      (by simpa only [Scheme.topIso_hom, Iso.refl_hom, Category.id_comp] using
        (Scheme.Hom.resLE_comp_ι f (U := ⊤) (V := U) (by simp)))
      (by simpa only [Scheme.topIso_hom, Iso.refl_hom, Category.id_comp] using
        (Scheme.Hom.resLE_comp_ι g (U := ⊤) (V := V) (by simp)))
  simpa only [p, q, Scheme.Hom.resLE_comp_ι] using unique_pullback_iso h' U.ι V.ι

theorem fiber_product_over_open_conditional : fiber_product_over_open.{u} := by
  intro X Y S f g W
  let P := (pullback.fst f g ≫ f) ⁻¹ᵁ W
  have hp : P = pullback.fst f g ⁻¹ᵁ (f ⁻¹ᵁ W) := Scheme.Hom.comp_preimage _ _ _
  have hq : P = pullback.snd f g ⁻¹ᵁ (g ⁻¹ᵁ W) := by
    change (pullback.fst f g ≫ f) ⁻¹ᵁ W = _
    rw [pullback.condition, Scheme.Hom.comp_preimage]
  let p := (pullback.fst f g).resLE (f ⁻¹ᵁ W) P hp.le
  let q := (pullback.snd f g).resLE (g ⁻¹ᵁ W) P hq.le
  have h : IsPullback p q (f ∣_ W) (g ∣_ W) := by
    simpa only [Scheme.Hom.resLE_eq_morphismRestrict] using
      Scheme.Hom.isPullback_resLE (IsPullback.of_hasPullback f g) (US := W)
        (UT := g ⁻¹ᵁ W) (UX := f ⁻¹ᵁ W) le_rfl le_rfl (UY := P)
        (by rw [← hp, ← hq, inf_idem])
  simpa only [p, q, Scheme.Hom.resLE_comp_ι] using
    unique_pullback_iso h (f ⁻¹ᵁ W).ι (g ⁻¹ᵁ W).ι

theorem reassociate_fiber_product_conditional : reassociate_fiber_product.{u} := by
  intro X Y Z S T f g h k
  refine ⟨pullbackAssoc f g h k, ⟨by simp, by simp, by simp⟩, ?_⟩
  intro e he
  apply Iso.ext
  apply pullback.hom_ext
  · simpa using he.1
  · apply pullback.hom_ext
    · simpa only [Category.assoc, pullbackAssoc_hom_snd_fst] using he.2.1
    · simpa only [Category.assoc, pullbackAssoc_hom_snd_snd] using he.2.2

theorem reassociate_fiber_product_natural_conditional :
    reassociate_fiber_product_natural.{u} := by
  intro X Y Z S T Z' f g h k m
  dsimp only
  apply pullback.hom_ext
  · simp
  · apply pullback.hom_ext <;> simp

theorem base_change_fiber_product_conditional : base_change_fiber_product.{u} := by
  intro X Y S T f g k
  let l := pullback.fst f g ≫ f
  let px := pullback.fst l k ≫ pullback.fst f g
  let py := pullback.fst l k ≫ pullback.snd f g
  let pt := pullback.snd l k
  have hx : px ≫ f = pt ≫ k := by
    simpa only [px, pt, Category.assoc] using pullback.condition (f := l) (g := k)
  have hy : py ≫ g = pt ≫ k := by
    rw [show py ≫ g = px ≫ f by
      dsimp only [py, px]
      rw [Category.assoc, Category.assoc, pullback.condition (f := f) (g := g)]]
    exact hx
  let a := pullback.lift px pt hx
  let b := pullback.lift py pt hy
  have h₁ : IsPullback b (pullback.fst l k) (pullback.fst g k) (pullback.snd f g) := by
    apply IsPullback.of_right (h₁₂ := pullback.snd g k) (h₂₂ := g)
      (v₁₃ := k)
    · simpa only [b, pullback.lift_snd, ← pullback.condition (f := f) (g := g)]
        using (IsPullback.of_hasPullback l k).flip
    · exact pullback.lift_fst _ _ _
    · exact (IsPullback.of_hasPullback g k).flip
  have h₂ : IsPullback a b (pullback.snd f k) (pullback.snd g k) :=
    (IsPullback.of_hasPullback f g).paste_twist_right (IsPullback.of_hasPullback f k)
      (pullback.fst g k) (pullback.snd g k) pullback.condition _ _ h₁.flip
      (pullback.lift_fst _ _ _) (by simp [a, b])
  let e := h₂.isoPullback
  have he : e.hom ≫ pullback.fst _ _ ≫ pullback.fst f k = px ∧
      e.hom ≫ pullback.snd _ _ ≫ pullback.fst g k = py ∧
      e.hom ≫ pullback.fst _ _ ≫ pullback.snd f k = pt := by
    simp only [e, h₂.isoPullback_hom_fst_assoc, h₂.isoPullback_hom_snd_assoc,
      a, b, pullback.lift_fst, pullback.lift_snd, and_self]
  refine ⟨e, he, ?_⟩
  intro i hi
  apply Iso.ext
  apply pullback.hom_ext
  · apply pullback.hom_ext
    · simpa only [Category.assoc] using hi.1.trans he.1.symm
    · simpa only [Category.assoc] using hi.2.2.trans he.2.2.symm
  · apply pullback.hom_ext
    · simpa only [Category.assoc] using hi.2.1.trans he.2.1.symm
    · simp only [Category.assoc, ← pullback.condition]
      exact hi.2.2.trans he.2.2.symm

theorem compose_base_changes_conditional : compose_base_changes.{u} := by
  intro X S T U f g h
  refine ⟨pullbackLeftPullbackSndIso f g h, ⟨by simp, by simp⟩, ?_⟩
  intro e he
  apply Iso.ext
  apply pullback.hom_ext
  · simpa using he.1
  · simpa using he.2

theorem compose_base_changes_assoc_conditional : compose_base_changes_assoc.{u} := by
  intro X S T U V f g h k
  dsimp only
  apply pullback.hom_ext <;> simp

private theorem pullback_restrict_chart {X S T : Scheme.{u}} (f : X ⟶ S) (g : T ⟶ S)
    (U : S.Opens) (V : T.Opens) (hV : V ≤ g ⁻¹ᵁ U) :
    let P := pullback.snd f g ⁻¹ᵁ V
    ∃ r : P.toScheme ⟶ (f ⁻¹ᵁ U).toScheme,
      r ≫ (f ⁻¹ᵁ U).ι = P.ι ≫ pullback.fst f g ∧
      IsPullback r (pullback.snd f g ∣_ V) (f ∣_ U) (g.resLE U V hV) := by
  let P := pullback.snd f g ⁻¹ᵁ V
  have hP : P ≤ pullback.fst f g ⁻¹ᵁ (f ⁻¹ᵁ U) := by
    rw [← Scheme.Hom.comp_preimage, pullback.condition, Scheme.Hom.comp_preimage]
    exact (pullback.snd f g).preimage_mono hV
  let r := (pullback.fst f g).resLE (f ⁻¹ᵁ U) P hP
  have hr : r ≫ (f ⁻¹ᵁ U).ι = P.ι ≫ pullback.fst f g := Scheme.Hom.resLE_comp_ι _ _
  exact ⟨r, hr, (IsPullback.of_hasPullback f g).paste_twist_right
    (isPullback_morphismRestrict f U).flip V.ι (g.resLE U V hV)
    (Scheme.Hom.resLE_comp_ι _ _).symm P.ι (pullback.snd f g ∣_ V)
    (isPullback_morphismRestrict (pullback.snd f g) V).flip hr (by
      rw [← cancel_mono U.ι]
      simp only [Category.assoc, morphismRestrict_ι, Scheme.Hom.resLE_comp_ι,
        morphismRestrict_ι_assoc]
      rw [← Category.assoc r, hr, Category.assoc, pullback.condition])⟩

open Specs.SchemeFoundations.AffineFiberProducts in
theorem affine_base_change_chart_conditional : affine_base_change_chart.{u} := by
  intro X S T f g U V hV R A R' a b eU eA eV ha hb
  let P := pullback.snd f g ⁻¹ᵁ V
  obtain ⟨r, hr, hp⟩ := pullback_restrict_chart f g U V hV
  change r ≫ (f ⁻¹ᵁ U).ι = P.ι ≫ pullback.fst f g at hr
  have ht : IsPullback (fst a b ≫ eA.inv) (snd a b ≫ eV.inv)
      (f ∣_ U) (g.resLE U V hV) :=
    (SchemeFoundations.AffineFiberProducts.affine_fiber_product a b).of_iso'
      (Iso.refl _) eA eV eU (by simp) (by simp) ha hb
  let e : tensorSpectrum a b ≅ P.toScheme := ht.isoPullback ≪≫ hp.isoPullback.symm
  have he : e.hom ≫ P.ι ≫ pullback.fst f g = fst a b ≫ eA.inv ≫ (f ⁻¹ᵁ U).ι ∧
      e.hom ≫ (pullback.snd f g ∣_ V) = snd a b ≫ eV.inv := by
    rw [← hr]
    simp only [e, Iso.trans_hom, Iso.symm_hom, Category.assoc, hp.isoPullback_inv_fst_assoc,
      hp.isoPullback_inv_snd, ht.isoPullback_hom_fst_assoc, ht.isoPullback_hom_snd, and_self]
  refine ⟨e, he, ?_⟩
  intro i hi
  apply Iso.ext
  apply hp.hom_ext
  · rw [← cancel_mono (f ⁻¹ᵁ U).ι, Category.assoc, Category.assoc, hr]
    exact hi.1.trans he.1.symm
  · exact hi.2.trans he.2.symm

theorem affine_base_change_conditional
    (local_test : Specs.SchemeFoundations.AffineMorphismCriterion.affine_local_test.{u}) :
    affine_base_change.{u} := by
  intro X S T f g hf
  let p := pullback.snd f g
  have charts (t : T) :
      ∃ V : T.Opens, t ∈ V ∧ IsAffineOpen V ∧ IsAffineOpen (p ⁻¹ᵁ V) := by
    obtain ⟨U, hU, htU, -⟩ :=
      exists_isAffineOpen_mem_and_subset (Opens.mem_top (g t))
    obtain ⟨V, hV, htV, hVU⟩ :=
      exists_isAffineOpen_mem_and_subset (show t ∈ g ⁻¹ᵁ U from htU)
    let : IsAffine U.toScheme := hU
    let : IsAffine V.toScheme := hV
    let : IsAffine (f ⁻¹ᵁ U).toScheme := (local_test f).1.mp hf U hU
    let a := (f ∣_ U).appTop
    let b := (g.resLE U V hVU).appTop
    obtain ⟨e, -, -⟩ := affine_base_change_chart_conditional f g U V hVU a b
      U.toScheme.isoSpec (f ⁻¹ᵁ U).toScheme.isoSpec V.toScheme.isoSpec
      (Scheme.isoSpec_hom_naturality (f ∣_ U))
      (Scheme.isoSpec_hom_naturality (g.resLE U V hVU))
    exact ⟨V, htV, hV, IsAffine.of_isIso e.inv⟩
  choose V ht hV hp using charts
  have cover : IsOpenCover V := IsOpenCover.mk <|
    top_le_iff.mp (fun t _ => le_iSup V t (ht t))
  exact (local_test p).2.mpr ⟨T, V, cover, fun t => ⟨hV t, hp t⟩⟩

end SchemeFoundations.FiberProductRestrictions

universe v8_closure_fc96ceb7d4ad45d7_u0
theorem _root_.«SchemeFoundations».«FiberProductRestrictions».«affine_base_change» : _root_.«Specs».«SchemeFoundations».«FiberProductRestrictions».«affine_base_change».{v8_closure_fc96ceb7d4ad45d7_u0} :=
  @_root_.«SchemeFoundations».«FiberProductRestrictions».«affine_base_change_conditional».{v8_closure_fc96ceb7d4ad45d7_u0} (@_root_.«SchemeFoundations».«AffineMorphismCriterion».«affine_local_test».{v8_closure_fc96ceb7d4ad45d7_u0})
theorem _root_.«SchemeFoundations».«FiberProductRestrictions».«affine_base_change_chart» : _root_.«Specs».«SchemeFoundations».«FiberProductRestrictions».«affine_base_change_chart».{v8_closure_fc96ceb7d4ad45d7_u0} :=
  @_root_.«SchemeFoundations».«FiberProductRestrictions».«affine_base_change_chart_conditional».{v8_closure_fc96ceb7d4ad45d7_u0}
theorem _root_.«SchemeFoundations».«FiberProductRestrictions».«base_change_fiber_product» : _root_.«Specs».«SchemeFoundations».«FiberProductRestrictions».«base_change_fiber_product».{v8_closure_fc96ceb7d4ad45d7_u0} :=
  @_root_.«SchemeFoundations».«FiberProductRestrictions».«base_change_fiber_product_conditional».{v8_closure_fc96ceb7d4ad45d7_u0}
theorem _root_.«SchemeFoundations».«FiberProductRestrictions».«compose_base_changes» : _root_.«Specs».«SchemeFoundations».«FiberProductRestrictions».«compose_base_changes».{v8_closure_fc96ceb7d4ad45d7_u0} :=
  @_root_.«SchemeFoundations».«FiberProductRestrictions».«compose_base_changes_conditional».{v8_closure_fc96ceb7d4ad45d7_u0}
theorem _root_.«SchemeFoundations».«FiberProductRestrictions».«compose_base_changes_assoc» : _root_.«Specs».«SchemeFoundations».«FiberProductRestrictions».«compose_base_changes_assoc».{v8_closure_fc96ceb7d4ad45d7_u0} :=
  @_root_.«SchemeFoundations».«FiberProductRestrictions».«compose_base_changes_assoc_conditional».{v8_closure_fc96ceb7d4ad45d7_u0}
theorem _root_.«SchemeFoundations».«FiberProductRestrictions».«fiber_product_over_open» : _root_.«Specs».«SchemeFoundations».«FiberProductRestrictions».«fiber_product_over_open».{v8_closure_fc96ceb7d4ad45d7_u0} :=
  @_root_.«SchemeFoundations».«FiberProductRestrictions».«fiber_product_over_open_conditional».{v8_closure_fc96ceb7d4ad45d7_u0}
theorem _root_.«SchemeFoundations».«FiberProductRestrictions».«open_fiber_product» : _root_.«Specs».«SchemeFoundations».«FiberProductRestrictions».«open_fiber_product».{v8_closure_fc96ceb7d4ad45d7_u0} :=
  @_root_.«SchemeFoundations».«FiberProductRestrictions».«open_fiber_product_conditional».{v8_closure_fc96ceb7d4ad45d7_u0}
theorem _root_.«SchemeFoundations».«FiberProductRestrictions».«reassociate_fiber_product» : _root_.«Specs».«SchemeFoundations».«FiberProductRestrictions».«reassociate_fiber_product».{v8_closure_fc96ceb7d4ad45d7_u0} :=
  @_root_.«SchemeFoundations».«FiberProductRestrictions».«reassociate_fiber_product_conditional».{v8_closure_fc96ceb7d4ad45d7_u0}
theorem _root_.«SchemeFoundations».«FiberProductRestrictions».«reassociate_fiber_product_natural» : _root_.«Specs».«SchemeFoundations».«FiberProductRestrictions».«reassociate_fiber_product_natural».{v8_closure_fc96ceb7d4ad45d7_u0} :=
  @_root_.«SchemeFoundations».«FiberProductRestrictions».«reassociate_fiber_product_natural_conditional».{v8_closure_fc96ceb7d4ad45d7_u0}
