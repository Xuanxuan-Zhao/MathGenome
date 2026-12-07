import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.ClosedSubschemes
import Mathlib.RingTheory.Localization.Algebra
import Mathlib.Topology.Sheaves.Sheafify

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

universe u v

namespace SchemeFoundations.ClosedSubschemes

open Specs.SchemeFoundations.ClosedSubschemes

noncomputable section

set_option backward.isDefEq.respectTransparency false

def closedSubschemeEquivalence_conditional : closedSubschemeEquivalenceType.{u} :=
  Specs.SchemeFoundations.ClosedSubschemes.closedSubschemeEquivalence

private theorem mem_idealSections {X : Scheme.{u}} (I : X.IdealSheafData)
    {U : X.Opens} (s : Γ(X, U)) :
    s ∈ idealSections I U ↔
      ∀ (V : X.affineOpens) (h : V.1 ≤ U),
        X.presheaf.map (homOfLE h).op s ∈ I.ideal V := by
  simp only [idealSections, Ideal.mem_iInf, Ideal.mem_comap]

theorem ideal_sections_on_affine_conditional : ideal_sections_on_affine.{u} := by
  intro X I U
  ext s
  rw [mem_idealSections]
  constructor
  · intro h
    simpa using h U le_rfl
  · intro hs V h
    exact I.ideal_le_comap_ideal (show V ≤ U from h) hs

theorem ideal_sections_on_basic_open_conditional : ideal_sections_on_basic_open.{u} := by
  intro X I U s
  let R := Γ(X, U)
  let S := Γ(X, X.affineBasicOpen s)
  let : Algebra R S := (X.presheaf.map (homOfLE (X.basicOpen_le s)).op).hom.toAlgebra
  have : IsLocalization.Away s S := U.2.isLocalization_basicOpen s
  have hJ : (I.ideal U).map (algebraMap R S) = I.ideal (X.affineBasicOpen s) :=
    I.map_ideal_basicOpen U s
  let e := (LinearEquiv.ofEq _ _ hJ).restrictScalars R
  let l := Algebra.idealMap S (I.ideal U)
  refine ⟨(IsLocalizedModule.iso (Submonoid.powers s) l).trans e, ?_⟩
  intro a
  rw [LinearEquiv.trans_apply, IsLocalizedModule.iso_mk_one]
  rfl

/-- A sheaf map vanishes on an ideal on all opens if it vanishes on the affine basis. -/
private theorem le_ker_on_opens {X : Scheme.{u}} {F : TopCat.Sheaf CommRingCat.{u} X}
    (q : X.sheaf ⟶ F) (I : X.IdealSheafData)
    (h : ∀ U : X.affineOpens, I.ideal U ≤ RingHom.ker (q.hom.app (op U.1)).hom)
    (U : X.Opens) : idealSections I U ≤ RingHom.ker (q.hom.app (op U)).hom := by
  intro s hs
  change q.hom.app (op U) s = 0
  apply TopCat.Presheaf.section_ext F U
  intro x hx
  obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hVU⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open hx U.2
  have hz : q.hom.app (op V) (X.presheaf.map (homOfLE hVU).op s) = 0 :=
    h ⟨V, hV⟩ ((mem_idealSections I s).mp hs ⟨V, hV⟩ hVU)
  have hn := q.hom.naturality_apply (homOfLE hVU).op s
  change q.hom.app (op V) (X.presheaf.map (homOfLE hVU).op s) = _ at hn
  rw [hz] at hn
  calc
    _ = TopCat.Presheaf.germ F.obj V x hxV (F.obj.map (homOfLE hVU).op (q.hom.app (op U) s)) :=
      (TopCat.Presheaf.germ_res_apply F.obj (homOfLE hVU) x hxV _).symm
    _ = TopCat.Presheaf.germ F.obj V x hxV 0 :=
      congrArg (fun t => TopCat.Presheaf.germ F.obj V x hxV t) hn.symm
    _ = _ := (map_zero _).trans (map_zero _).symm

private theorem structureMap_kernel {X Z : Scheme.{u}} (f : Z ⟶ X) [IsClosedImmersion f]
    (U : X.Opens) : RingHom.ker (f.app U).hom = idealSections f.ker U := by
  refine le_antisymm ?_ (le_ker_on_opens (structureMap f) f.ker (fun V => (f.ker_apply V).le) U)
  intro s hs
  rw [mem_idealSections]
  intro V h
  rw [f.ker_apply V]
  change f.c.app (op V.1) (X.presheaf.map (homOfLE h).op s) = 0
  have hz : f.c.app (op U) s = 0 := hs
  rw [f.c.naturality_apply, hz, map_zero]

private theorem idealSections_restrict {X : Scheme.{u}} (I : X.IdealSheafData)
    {U V : X.Opens} (h : V ≤ U) :
    idealSections I U ≤ (idealSections I V).comap (X.presheaf.map (homOfLE h).op).hom := by
  intro s hs
  change X.presheaf.map (homOfLE h).op s ∈ idealSections I V
  rw [mem_idealSections]
  intro W hW
  rw [← ConcreteCategory.comp_apply, ← X.presheaf.map_comp]
  exact (mem_idealSections I s).mp hs W (hW.trans h)

private def quotientPresheaf {X : Scheme.{u}} (I : X.IdealSheafData) :
    TopCat.Presheaf CommRingCat.{u} X where
  obj U := CommRingCat.of (Γ(X, U.unop) ⧸ idealSections I U.unop)
  map {U V} i := CommRingCat.ofHom
    (Ideal.quotientMap _ (X.presheaf.map i).hom (idealSections_restrict I i.unop.le))
  map_id U := by
    apply CommRingCat.hom_ext
    apply Ideal.Quotient.ringHom_ext
    ext s
    change Ideal.quotientMap (idealSections I U.unop) (X.presheaf.map (𝟙 U)).hom
      (idealSections_restrict I (𝟙 U).unop.le) (Ideal.Quotient.mk (idealSections I U.unop) s) =
      Ideal.Quotient.mk _ s
    simp
  map_comp {U V W} i j := by
    apply CommRingCat.hom_ext
    apply Ideal.Quotient.ringHom_ext
    ext s
    simp only [RingHom.comp_apply, CommRingCat.hom_comp, CommRingCat.hom_ofHom,
      Ideal.quotientMap_mk, Functor.map_comp]

private def toQuotient {X : Scheme.{u}} (I : X.IdealSheafData) :
    X.presheaf ⟶ quotientPresheaf I where
  app U := CommRingCat.ofHom (Ideal.Quotient.mk (idealSections I U.unop))
  naturality {U V} i := by
    apply CommRingCat.hom_ext
    exact (Ideal.quotientMap_comp_mk (idealSections_restrict I i.unop.le)).symm

private def quotientFactor {X : Scheme.{u}} (I : X.IdealSheafData)
    {F : TopCat.Sheaf CommRingCat.{u} X} (q : X.sheaf ⟶ F)
    (h : ∀ U : X.Opens, idealSections I U ≤ RingHom.ker (q.hom.app (op U)).hom) :
    quotientPresheaf I ⟶ F.obj where
  app U := CommRingCat.ofHom
    (Ideal.Quotient.lift _ (q.hom.app U).hom fun _ hs => h U.unop hs)
  naturality {U V} i := by
    apply CommRingCat.hom_ext
    apply Ideal.Quotient.ringHom_ext
    ext s
    simp only [RingHom.comp_apply, CommRingCat.hom_comp, CommRingCat.hom_ofHom,
      quotientPresheaf, Ideal.quotientMap_mk, Ideal.Quotient.lift_mk]
    exact q.hom.naturality_apply i s

private theorem toQuotient_factor {X : Scheme.{u}} (I : X.IdealSheafData)
    {F : TopCat.Sheaf CommRingCat.{u} X} (q : X.sheaf ⟶ F)
    (h : ∀ U : X.Opens, idealSections I U ≤ RingHom.ker (q.hom.app (op U)).hom) :
    toQuotient I ≫ quotientFactor I q h = q.hom := by
  ext U s
  exact Ideal.Quotient.lift_mk (idealSections I U) (q.hom.app (op U)).hom (fun _ hs => h U hs)

private theorem stalk_surjective_of_affine {X : Scheme.{u}} {P Q : TopCat.Presheaf CommRingCat.{u} X}
    (q : P ⟶ Q) (h : ∀ U : X.affineOpens, Function.Surjective (q.app (op U.1)))
    (x : X) : Function.Surjective ((TopCat.Presheaf.stalkFunctor CommRingCat x).map q) := by
  intro t
  obtain ⟨U, hx, hU, a, rfl⟩ :=
    TopCat.Presheaf.exists_mem_germ_eq_of_isBasis X.isBasis_affineOpens Q x t
  obtain ⟨b, rfl⟩ := h ⟨U, hU⟩ a
  exact ⟨P.germ U x hx b, TopCat.Presheaf.stalkFunctor_map_germ_apply U x hx q b⟩

theorem structure_sheaf_quotient_conditional : structure_sheaf_quotient.{u} := by
  intro Z X f hf
  let I := f.ker
  let P := quotientPresheaf I
  let J := Opens.grothendieckTopology X
  let Q := (presheafToSheaf J CommRingCat.{u}).obj P
  let a : P ⟶ (pushedStructure f).obj :=
    quotientFactor I (structureMap f) fun U => (structureMap_kernel f U).ge
  let α : Q ⟶ pushedStructure f := ⟨sheafifyLift J a (pushedStructure f).property⟩
  have ha : toSheafify J P ≫ α.hom = a := toSheafify_sheafifyLift _ _ _
  have hα : IsIso α := by
    apply (TopCat.Presheaf.isIso_iff_stalkFunctor_map_iso α).2
    intro x
    let K := TopCat.Presheaf.stalkFunctor CommRingCat x
    have hK : IsIso (K.map (toSheafify J P)) :=
      TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso x CommRingCat P
    have ha_inj : ∀ U ∈ {U : X.Opens | IsAffineOpen U}, Function.Injective (a.app (op U)) := by
      intro U _
      exact RingHom.lift_injective_of_ker_le_ideal _ _ (structureMap_kernel f U).le
    have ha_surj : ∀ U : X.affineOpens, Function.Surjective (a.app (op U.1)) := by
      intro U
      exact Ideal.Quotient.lift_surjective_of_surjective _ _ (f.app_surjective U.1 U.2)
    have hKa : IsIso (K.map a) := (ConcreteCategory.isIso_iff_bijective _).2
      ⟨TopCat.Presheaf.stalkFunctor_map_injective_of_isBasis X.isBasis_affineOpens ha_inj x,
        stalk_surjective_of_affine a ha_surj x⟩
    have : IsIso (K.map (toSheafify J P) ≫ K.map α.hom) := by rw [← K.map_comp, ha]; infer_instance
    exact IsIso.of_isIso_comp_left (K.map (toSheafify J P)) _
  refine ⟨structureMap_kernel f, ?_⟩
  intro G g hg
  let b := quotientFactor I g (le_ker_on_opens g I hg)
  let β : Q ⟶ G := ⟨sheafifyLift J b G.property⟩
  have hb : toSheafify J P ≫ β.hom = b := toSheafify_sheafifyLift _ _ _
  let p : X.sheaf ⟶ Q := ⟨toQuotient I ≫ toSheafify J P⟩
  have hpa : p ≫ α = structureMap f := by
    apply Sheaf.hom_ext
    change (toQuotient I ≫ toSheafify J P) ≫ α.hom = f.c
    rw [Category.assoc, ha]
    exact toQuotient_factor I (structureMap f) _
  have hpb : p ≫ β = g := by
    apply Sheaf.hom_ext
    change (toQuotient I ≫ toSheafify J P) ≫ β.hom = g.hom
    rw [Category.assoc, hb]
    exact toQuotient_factor I g _
  refine ⟨inv α ≫ β, ?_, ?_⟩
  · change structureMap f ≫ (inv α ≫ β) = g
    rw [← hpa, Category.assoc, IsIso.hom_inv_id_assoc, hpb]
  · intro k hk
    rw [IsIso.eq_inv_comp]
    apply Sheaf.hom_ext
    change α.hom ≫ k.hom = β.hom
    apply sheafify_hom_ext J _ _ G.property
    rw [← Category.assoc, ha, hb]
    have he (U : X.Opensᵒᵖ) : Epi ((toQuotient I).app U) :=
      ConcreteCategory.epi_of_surjective _ (Ideal.Quotient.mk_surjective (I := idealSections I U.unop))
    have : Epi (toQuotient I) := NatTrans.epi_of_epi_app _
    rw [← cancel_epi (toQuotient I), ← Category.assoc, toQuotient_factor I (structureMap f) _,
      toQuotient_factor I g _]
    exact congrArg (fun η : X.sheaf ⟶ G => η.hom) hk

theorem structure_stalk_quotient_conditional : structure_stalk_quotient.{u} := by
  intro Z X f hf x
  let Q := (pushedStructure f).obj
  let q : X.presheaf.stalk x ⟶ TopCat.Presheaf.stalk Q x :=
    (TopCat.Presheaf.stalkFunctor CommRingCat x).map f.c
  have hk : RingHom.ker q.hom = idealStalk f.ker x := by
    apply le_antisymm
    · intro t ht
      obtain ⟨U, hxU, hU, s, rfl⟩ :=
        TopCat.Presheaf.exists_mem_germ_eq_of_isBasis X.isBasis_affineOpens X.presheaf x t
      have hs : TopCat.Presheaf.germ Q U x hxU (f.app U s) =
          TopCat.Presheaf.germ Q U x hxU 0 := by
        change q (X.presheaf.germ U x hxU s) = 0 at ht
        rw [map_zero]
        exact (TopCat.Presheaf.stalkFunctor_map_germ_apply U x hxU f.c s).symm.trans ht
      obtain ⟨V, hxV, hV, hVU, hVU', hzero⟩ :=
        TopCat.Presheaf.germ_eq_of_isBasis X.isBasis_affineOpens Q x hxU hxU hs
      have hv : X.presheaf.map (homOfLE hVU).op s ∈ f.ker.ideal ⟨V, hV⟩ := by
        rw [f.ker_apply]
        change f.c.app (op V) (X.presheaf.map (homOfLE hVU).op s) = 0
        rw [f.c.naturality_apply]
        exact hzero.trans (map_zero (Q.map (homOfLE hVU').op).hom)
      rw [← X.presheaf.germ_res_apply (homOfLE hVU) x hxV]
      exact (le_iSup (fun W : {W : X.affineOpens // x ∈ W.1} =>
        (f.ker.ideal W.1).map (X.presheaf.germ W.1.1 x W.2).hom) ⟨⟨V, hV⟩, hxV⟩)
        (Ideal.mem_map_of_mem _ hv)
    · refine iSup_le fun U => Ideal.map_le_iff_le_comap.mpr ?_
      intro s hs
      change q (X.presheaf.germ U.1.1 x U.2 s) = 0
      have hzero : f.c.app (op U.1.1) s = 0 := (f.ker_apply U.1).le hs
      change ((TopCat.Presheaf.stalkFunctor CommRingCat x).map f.c)
        (X.presheaf.germ U.1.1 x U.2 s) = 0
      rw [TopCat.Presheaf.stalkFunctor_map_germ_apply, hzero, map_zero]
  have hs : Function.Surjective q :=
    stalk_surjective_of_affine f.c (fun U => f.app_surjective U.1 U.2) x
  have hz : ∀ s ∈ idealStalk f.ker x, q.hom s = 0 := by
    rw [← hk]
    exact fun _ h => h
  let e := RingEquiv.ofBijective (Ideal.Quotient.lift _ q.hom hz)
    ⟨RingHom.lift_injective_of_ker_le_ideal _ hz hk.le,
      Ideal.Quotient.lift_surjective_of_surjective _ hz hs⟩
  refine ⟨e.toCommRingCatIso, CommRingCat.hom_ext ?_⟩
  exact Ideal.Quotient.lift_comp_mk _ _ hz

theorem subscheme_affine_description_conditional : subscheme_affine_description.{u} := by
  intro Z X f hf U
  let I := f.ker
  let g := I.subschemeCover.f U
  let e : Z ≅ I.subscheme := asIso f.toImage
  have he : e.inv ≫ f = I.subschemeι := by
    rw [← f.toImage_imageι]
    exact e.inv_hom_id_assoc _
  let k := g ≫ e.inv
  have hg : Set.range g = (I.subschemeι ⁻¹ᵁ U.1 : Set I.subscheme) :=
    congrArg (fun V : I.subscheme.Opens => (V : Set I.subscheme)) (I.opensRange_subschemeCover_map U)
  have hk : Set.range k = Set.range (f ⁻¹ᵁ U.1).ι := by
    change Set.range (e.inv ∘ g) = Set.range (Subtype.val : (f ⁻¹ᵁ U.1) → Z)
    rw [Set.range_comp, hg, Subtype.range_coe]
    ext z
    change (∃ w, I.subschemeι w ∈ U.1 ∧ e.inv w = z) ↔ f z ∈ U.1
    constructor
    · rintro ⟨w, hw, rfl⟩
      simpa only [← he, Scheme.Hom.comp_apply] using hw
    · intro hz
      refine ⟨e.hom z, ?_, ?_⟩
      · change (e.hom ≫ I.subschemeι) z ∈ U.1
        simpa only [show e.hom ≫ I.subschemeι = f from f.toImage_imageι] using hz
      · change (e.hom ≫ e.inv) z = z
        rw [e.hom_inv_id]
        rfl
  let a := IsOpenImmersion.isoOfRangeEq k (f ⁻¹ᵁ U.1).ι hk
  refine ⟨a.symm, ?_⟩
  rw [← cancel_mono U.1.ι, morphismRestrict_ι]
  change (f ⁻¹ᵁ U.1).ι ≫ f =
    (a.inv ≫ quotientImmersion Γ(X, U) (I.ideal U) ≫ U.2.isoSpec.inv) ≫ U.1.ι
  have ha : a.inv ≫ k = (f ⁻¹ᵁ U.1).ι := IsOpenImmersion.isoOfRangeEq_inv_fac _ _ _
  rw [← ha, Category.assoc, show k ≫ f = g ≫ I.subschemeι by simp [k, he],
    I.subschemeCover_map_subschemeι]
  simp only [Scheme.IdealSheafData.glueDataObjι, Category.assoc]

theorem closed_immersion_iff_affine_cover_quotient_conditional :
    closed_immersion_iff_affine_cover_quotient.{u,v} := by
  intro Z X f ι U hU
  constructor
  · intro hf i
    exact ⟨_, subscheme_affine_description_conditional f (U i)⟩
  · intro h
    refine IsZariskiLocalAtTarget.of_iSup_eq_top (P := @IsClosedImmersion)
      (fun i => (U i).1) hU.iSup_eq_top ?_
    intro i
    obtain ⟨I, e, he⟩ := h i
    rw [he]
    infer_instance

theorem closed_immersion_iff_exists_affine_cover_quotient_conditional :
    closed_immersion_iff_exists_affine_cover_quotient.{u} := by
  intro Z X f
  constructor
  · intro hf
    refine ⟨X.affineOpens, id, X.isBasis_affineOpens.isOpenCover, ?_⟩
    intro U
    exact ⟨_, subscheme_affine_description_conditional f U⟩
  · rintro ⟨ι, U, hU, h⟩
    exact (closed_immersion_iff_affine_cover_quotient_conditional f U hU).2 h

theorem closed_immersions_compose_conditional : closed_immersions_compose.{u} := by
  intro Z Y X f g hf hg
  infer_instance

theorem affine_quotient_conditional : affine_quotient.{u} := by
  intro R I
  let f := quotientImmersion R I
  have hclosed : IsClosedImmersion f := inferInstance
  have hrange : Set.range f = PrimeSpectrum.zeroLocus (I : Set R) := by
    change Set.range (PrimeSpectrum.comap (Ideal.Quotient.mk I)) = _
    rw [range_comap_of_surjective _ _ Ideal.Quotient.mk_surjective, Ideal.mk_ker]
  have hk : f.ker = affineIdeal R I := by
    apply Scheme.IdealSheafData.ext_of_isAffine
    rw [f.ker_apply, affineIdeal, Scheme.IdealSheafData.ofIdealTop_ideal]
    rw [show (homOfLE (le_top : (⊤ : (Spec R).Opens) ≤ ⊤)).op = 𝟙 (op ⊤) from rfl,
      (Spec R).presheaf.map_id, CommRingCat.hom_id, Ideal.map_id]
    let φ : R ⟶ CommRingCat.of (R ⧸ I) := CommRingCat.ofHom (Ideal.Quotient.mk I)
    have hφ : f.appTop = (Scheme.ΓSpecIso R).hom ≫ φ ≫ (Scheme.ΓSpecIso _).inv := by
      change (Spec.map φ).appTop = _
      rw [Scheme.ΓSpecIso_inv_naturality φ, Iso.hom_inv_id_assoc]
    change RingHom.ker f.appTop.hom = I.map (Scheme.ΓSpecIso R).inv.hom
    rw [hφ]
    let e := (Scheme.ΓSpecIso (CommRingCat.of (R ⧸ I))).commRingCatIsoToRingEquiv.symm
    change RingHom.ker (e.toRingHom.comp ((Ideal.Quotient.mk I).comp
      (Scheme.ΓSpecIso R).hom.hom)) = _
    rw [RingHom.ker_equiv_comp, ← RingHom.comap_ker, Ideal.mk_ker]
    exact Ideal.comap_symm (Scheme.ΓSpecIso R).commRingCatIsoToRingEquiv.symm
  refine ⟨hclosed, hrange, hk, ?_⟩
  rw [← hk]
  exact structure_sheaf_quotient_conditional f

end

end SchemeFoundations.ClosedSubschemes

universe v8_closure_7c282a9550e184ea_u0 v8_closure_7c282a9550e184ea_u1
theorem _root_.«SchemeFoundations».«ClosedSubschemes».«affine_quotient» : _root_.«Specs».«SchemeFoundations».«ClosedSubschemes».«affine_quotient».{v8_closure_7c282a9550e184ea_u0} :=
  @_root_.«SchemeFoundations».«ClosedSubschemes».«affine_quotient_conditional».{v8_closure_7c282a9550e184ea_u0}
noncomputable def _root_.«SchemeFoundations».«ClosedSubschemes».«closedSubschemeEquivalence» : _root_.«Specs».«SchemeFoundations».«ClosedSubschemes».«closedSubschemeEquivalenceType».{v8_closure_7c282a9550e184ea_u0} :=
  @_root_.«SchemeFoundations».«ClosedSubschemes».«closedSubschemeEquivalence_conditional».{v8_closure_7c282a9550e184ea_u0}
theorem _root_.«SchemeFoundations».«ClosedSubschemes».«closed_immersion_iff_affine_cover_quotient» : _root_.«Specs».«SchemeFoundations».«ClosedSubschemes».«closed_immersion_iff_affine_cover_quotient».{v8_closure_7c282a9550e184ea_u0, v8_closure_7c282a9550e184ea_u1} :=
  @_root_.«SchemeFoundations».«ClosedSubschemes».«closed_immersion_iff_affine_cover_quotient_conditional».{v8_closure_7c282a9550e184ea_u0, v8_closure_7c282a9550e184ea_u1}
theorem _root_.«SchemeFoundations».«ClosedSubschemes».«closed_immersion_iff_exists_affine_cover_quotient» : _root_.«Specs».«SchemeFoundations».«ClosedSubschemes».«closed_immersion_iff_exists_affine_cover_quotient».{v8_closure_7c282a9550e184ea_u0} :=
  @_root_.«SchemeFoundations».«ClosedSubschemes».«closed_immersion_iff_exists_affine_cover_quotient_conditional».{v8_closure_7c282a9550e184ea_u0}
theorem _root_.«SchemeFoundations».«ClosedSubschemes».«closed_immersions_compose» : _root_.«Specs».«SchemeFoundations».«ClosedSubschemes».«closed_immersions_compose».{v8_closure_7c282a9550e184ea_u0} :=
  @_root_.«SchemeFoundations».«ClosedSubschemes».«closed_immersions_compose_conditional».{v8_closure_7c282a9550e184ea_u0}
theorem _root_.«SchemeFoundations».«ClosedSubschemes».«ideal_sections_on_affine» : _root_.«Specs».«SchemeFoundations».«ClosedSubschemes».«ideal_sections_on_affine».{v8_closure_7c282a9550e184ea_u0} :=
  @_root_.«SchemeFoundations».«ClosedSubschemes».«ideal_sections_on_affine_conditional».{v8_closure_7c282a9550e184ea_u0}
theorem _root_.«SchemeFoundations».«ClosedSubschemes».«ideal_sections_on_basic_open» : _root_.«Specs».«SchemeFoundations».«ClosedSubschemes».«ideal_sections_on_basic_open».{v8_closure_7c282a9550e184ea_u0} :=
  @_root_.«SchemeFoundations».«ClosedSubschemes».«ideal_sections_on_basic_open_conditional».{v8_closure_7c282a9550e184ea_u0}
theorem _root_.«SchemeFoundations».«ClosedSubschemes».«structure_sheaf_quotient» : _root_.«Specs».«SchemeFoundations».«ClosedSubschemes».«structure_sheaf_quotient».{v8_closure_7c282a9550e184ea_u0} :=
  @_root_.«SchemeFoundations».«ClosedSubschemes».«structure_sheaf_quotient_conditional».{v8_closure_7c282a9550e184ea_u0}
theorem _root_.«SchemeFoundations».«ClosedSubschemes».«structure_stalk_quotient» : _root_.«Specs».«SchemeFoundations».«ClosedSubschemes».«structure_stalk_quotient».{v8_closure_7c282a9550e184ea_u0} :=
  @_root_.«SchemeFoundations».«ClosedSubschemes».«structure_stalk_quotient_conditional».{v8_closure_7c282a9550e184ea_u0}
theorem _root_.«SchemeFoundations».«ClosedSubschemes».«subscheme_affine_description» : _root_.«Specs».«SchemeFoundations».«ClosedSubschemes».«subscheme_affine_description».{v8_closure_7c282a9550e184ea_u0} :=
  @_root_.«SchemeFoundations».«ClosedSubschemes».«subscheme_affine_description_conditional».{v8_closure_7c282a9550e184ea_u0}
