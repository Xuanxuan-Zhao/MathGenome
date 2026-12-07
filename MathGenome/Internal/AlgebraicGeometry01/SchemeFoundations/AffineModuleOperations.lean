import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.AffineModuleOperations
import MathGenome.Internal.HomologicalAlgebraDeepening.DerivedFormalization.AffineModuleSheaves

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open scoped AlgebraicGeometry

universe u

namespace SchemeFoundations.AffineModuleOperations

noncomputable section

open Specs.SchemeFoundations.AssociatedAffineSheaves (moduleFunctor)
open Specs.SchemeFoundations.AffineModuleOperations (inclusion chart pushforwardSectionsIso
  qcInclusion sectionsOn IsPrincipalLocalizationComparison IsPullbackAdjunctionComparison
  IsPushforwardSectionsComparison)

open DerivedFormalization.AffineModuleSheaves (affineEquiv_exact tilde_exact
  qcPullbackIso qcPushforwardIso pullbackPreservesQC pushforwardPreservesQC)

def affineEquivalence :
    Specs.SchemeFoundations.AffineModuleOperations.affineEquivalenceType.{u} :=
  Specs.SchemeFoundations.AffineModuleOperations.affineEquivalence

private theorem inclusion_exact (A : CommRingCat.{u}) :
    PreservesFiniteLimits (inclusion A) ∧ PreservesFiniteColimits (inclusion A) := by
  let e := affineEquivalence A
  obtain ⟨h₁, h₂⟩ := tilde_exact A
  let : PreservesFiniteLimits (e.functor ⋙ inclusion A) := h₁
  let : PreservesFiniteColimits (e.functor ⋙ inclusion A) := h₂
  let i : e.inverse ⋙ (e.functor ⋙ inclusion A) ≅ inclusion A :=
    (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight e.counitIso _ ≪≫ Functor.leftUnitor _
  exact ⟨preservesFiniteLimits_of_natIso i, preservesFiniteColimits_of_natIso i⟩

theorem affine_exact :
    Specs.SchemeFoundations.AffineModuleOperations.affine_exact.{u} := by
  intro A
  obtain ⟨h₁, h₂, h₃, h₄⟩ := affineEquiv_exact A
  exact ⟨rfl, rfl, h₁, h₂, h₃, h₄, inclusion_exact A⟩

theorem exact_sequences :
    Specs.SchemeFoundations.AffineModuleOperations.exact_sequences.{u} := by
  intro A C
  obtain ⟨h₁, h₂⟩ := inclusion_exact A
  have : (inclusion A).Faithful := ObjectProperty.faithful_ι _
  exact (C.exact_map_iff_of_faithful (inclusion A)).symm

variable {A B : CommRingCat.{u}}

private def pullbackAdjunctionInCoordinates (φ : A ⟶ B) :
    moduleFunctor A ⋙ Scheme.Modules.pullback (Spec.map φ) ⊣
      moduleSpecΓFunctor ⋙ ModuleCat.restrictScalars φ.hom :=
  ((tilde.adjunction (R := A)).comp
      (Scheme.Modules.pullbackPushforwardAdjunction (Spec.map φ))).ofNatIsoRight
    (pushforwardSectionsIso φ)

private def scalarAdjunctionInCoordinates (φ : A ⟶ B) :
    ModuleCat.extendScalars φ.hom ⋙ moduleFunctor B ⊣
      moduleSpecΓFunctor ⋙ ModuleCat.restrictScalars φ.hom :=
  (ModuleCat.extendRestrictScalarsAdj φ.hom).comp (tilde.adjunction (R := B))

private def pullbackComparison (φ : A ⟶ B) :
    moduleFunctor A ⋙ Scheme.Modules.pullback (Spec.map φ) ≅
      ModuleCat.extendScalars φ.hom ⋙ moduleFunctor B :=
  (pullbackAdjunctionInCoordinates φ).leftAdjointUniq (scalarAdjunctionInCoordinates φ)

private def pushforwardComparison (φ : A ⟶ B) :
    moduleFunctor B ⋙ Scheme.Modules.pushforward (Spec.map φ) ≅
      ModuleCat.restrictScalars φ.hom ⋙ moduleFunctor A := by
  symm
  let R := ModuleCat.restrictScalars φ.hom
  let P := Scheme.Modules.pushforward (Spec.map φ)
  let i : R ≅ (moduleFunctor B ⋙ P) ⋙ moduleSpecΓFunctor (R := A) :=
    (Functor.leftUnitor R).symm ≪≫ Functor.isoWhiskerRight tilde.toTildeΓNatIso R ≪≫
      Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft (moduleFunctor B) (pushforwardSectionsIso φ).symm ≪≫
      (Functor.associator _ _ _).symm
  refine Functor.isoWhiskerRight i (moduleFunctor A) ≪≫ ?_
  refine NatIso.ofComponents (fun N => ?_) (fun {_ _} k => ?_)
  · let q := P.obj (tilde N)
    letI hq : IsIso q.fromTildeΓ := isIso_fromTildeΓ_pushforward φ (tilde N)
    let c := asIso q.fromTildeΓ
    exact c
  · exact (tilde.adjunction (R := A)).counit.naturality (P.map (tilde.map k))

private theorem pullbackComparison_adjunction (φ : A ⟶ B) :
    IsPullbackAdjunctionComparison φ (pullbackComparison φ) := by
  intro M N k
  let L := pullbackAdjunctionInCoordinates φ
  let R := scalarAdjunctionInCoordinates φ
  change L.homEquiv _ _ ((L.leftAdjointUniq R).hom.app M ≫ k) = R.homEquiv _ _ k
  rw [L.homEquiv_naturality_right, L.homEquiv_leftAdjointUniq_hom_app, Adjunction.homEquiv_unit]

private theorem pushforwardComparison_sections (φ : A ⟶ B) :
    IsPushforwardSectionsComparison φ (pushforwardComparison φ) := by
  intro N
  let P := Scheme.Modules.pushforward (Spec.map φ)
  let R := ModuleCat.restrictScalars φ.hom
  let F := tilde.adjunction (R := A)
  let e := pushforwardSectionsIso φ
  let j := R.map (tilde.isoTop N).hom ≫ e.inv.app (tilde N)
  change F.homEquiv _ _ ((moduleFunctor A).map j ≫ F.counit.app (P.obj (tilde N))) ≫
    e.hom.app (tilde N) = _
  have hj := (F.homEquiv (R.obj N) (P.obj (tilde N))).apply_symm_apply j
  calc
    _ = j ≫ e.hom.app (tilde N) := congrArg (fun k => k ≫ e.hom.app (tilde N)) hj
    _ = _ := by
      change (R.map (tilde.isoTop N).hom ≫ e.inv.app (tilde N)) ≫ e.hom.app (tilde N) =
        R.map (tilde.isoTop N).hom
      exact (Category.assoc _ _ _).trans
        ((congrArg (R.map (tilde.isoTop N).hom ≫ ·) (e.inv_hom_id_app (tilde N))).trans
          (Category.comp_id _))

theorem affine_adjoint_formulas :
    Specs.SchemeFoundations.AffineModuleOperations.affine_adjoint_formulas.{u} :=
  ⟨fun _ _ φ => pullbackComparison φ, fun φ => pushforwardComparison φ,
    fun _ _ => pullbackComparison_adjunction, fun _ _ => pushforwardComparison_sections⟩

theorem quasiCoherent_formulas :
    Specs.SchemeFoundations.AffineModuleOperations.quasiCoherent_formulas.{u} := by
  intro A B φ
  exact ⟨pullbackPreservesQC φ, pushforwardPreservesQC φ, ⟨qcPullbackIso φ⟩,
    ⟨qcPushforwardIso φ⟩⟩

open Scheme.Modules in
private def pullbackRestrictComparison {X Y P Q : Scheme.{u}} {f : X ⟶ Y}
    {g : P ⟶ Q} {i : P ⟶ X} {j : Q ⟶ Y} [IsOpenImmersion i] [IsOpenImmersion j]
    (h : i ≫ f = g ≫ j) :
    pullback f ⋙ restrictFunctor i ≅ restrictFunctor j ⋙ pullback g :=
  Functor.isoWhiskerLeft _ (restrictFunctorIsoPullback i) ≪≫
    pullbackComp i f ≪≫ pullbackCongr h ≪≫ (pullbackComp g j).symm ≪≫
    Functor.isoWhiskerRight (restrictFunctorIsoPullback j).symm _

private theorem chart_isPullback {X Y : Scheme.{u}} (f : X ⟶ Y) [IsAffineHom f]
    {U : Y.Opens} (hU : IsAffineOpen U) :
    IsPullback (Spec.map (f.app U)) (hU.preimage f).fromSpec hU.fromSpec f := by
  let hV := hU.preimage f
  have hw : Spec.map (f.app U) ≫ hU.fromSpec = hV.fromSpec ≫ f := by
    simpa only [Scheme.Hom.appLE_eq_app] using
      IsAffineOpen.SpecMap_appLE_fromSpec f hU hV le_rfl
  refine (isPullback_morphismRestrict f U).of_iso' hV.isoSpec.symm hU.isoSpec.symm
    (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
  · rw [← cancel_mono U.ι]
    simp only [Iso.symm_hom, Category.assoc, morphismRestrict_ι,
      IsAffineOpen.isoSpec_inv_ι]
    rw [← Category.assoc, IsAffineOpen.isoSpec_inv_ι, hw]
  · simp only [Iso.symm_hom, Iso.refl_hom, Category.comp_id, IsAffineOpen.isoSpec_inv_ι]
  · simp only [Iso.symm_hom, Iso.refl_hom, Category.comp_id, IsAffineOpen.isoSpec_inv_ι]
  · simp

private def openImmersionStructureMap {P X : Scheme.{u}} (i : P ⟶ X) [IsOpenImmersion i] :
    P.ringCatSheaf ⟶ (i.opensFunctor.sheafPushforwardContinuous RingCat.{u}
      (Opens.grothendieckTopology P) (Opens.grothendieckTopology X)).obj X.ringCatSheaf :=
  let α : P.presheaf ⟶ i.opensFunctor.op ⋙ X.presheaf := { app U := (i.appIso U.unop).inv }
  ⟨Functor.whiskerRight α (forget₂ CommRingCat RingCat)⟩

set_option backward.isDefEq.respectTransparency false in
private lemma pullbackSquare_app {X Y P Q : Scheme.{u}} {f : X ⟶ Y}
    {g : P ⟶ Q} {i : P ⟶ X} {j : Q ⟶ Y} [IsOpenImmersion i] [IsOpenImmersion j]
    (H : IsPullback g i j f) (W : Q.Opens) :
    (j.appIso W).inv ≫ f.app (j ''ᵁ W) ≫ X.presheaf.map
        (eqToHom (IsOpenImmersion.image_preimage_eq_preimage_image_of_isPullback H W)).op =
      g.app W ≫ (i.appIso (g ⁻¹ᵁ W)).inv := by
  have e := IsOpenImmersion.image_preimage_eq_preimage_image_of_isPullback H W
  have hf : f.app (j ''ᵁ W) ≫ X.presheaf.map (eqToHom e).op =
      f.appLE (j ''ᵁ W) (i ''ᵁ (g ⁻¹ᵁ W)) e.le := rfl
  rw [← cancel_epi (j.appIso W).hom, ← cancel_mono (i.appIso (g ⁻¹ᵁ W)).hom]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id, Category.comp_id]
  rw [← Category.assoc (f.app _) (X.presheaf.map _) _, hf]
  rw [Scheme.Hom.appIso_hom' i, Scheme.Hom.appIso_hom' j, Scheme.Hom.app_eq_appLE g]
  rw [Scheme.Hom.appLE_comp_appLE, Scheme.Hom.appLE_comp_appLE]
  congr 1
  exact H.w.symm

open Scheme.Modules in
set_option backward.isDefEq.respectTransparency false in
private def pushforwardRestrictComparison {X Y P Q : Scheme.{u}} {f : X ⟶ Y}
    {g : P ⟶ Q} {i : P ⟶ X} {j : Q ⟶ Y} [IsOpenImmersion i] [IsOpenImmersion j]
    (H : IsPullback g i j f) :
    pushforward f ⋙ restrictFunctor j ≅ restrictFunctor i ⋙ pushforward g := by
  let J (T : Scheme.{u}) := Opens.grothendieckTopology (T : TopCat)
  let F := j.opensFunctor ⋙ Opens.map f.base
  let G := Opens.map g.base ⋙ i.opensFunctor
  haveI : F.IsContinuous (J Q) (J X) := Functor.isContinuous_comp _ _ _ (J Y) _
  haveI : G.IsContinuous (J Q) (J X) := Functor.isContinuous_comp _ _ _ (J P) _
  let e : G ≅ F :=
    NatIso.ofComponents (fun W => eqToIso
      (IsOpenImmersion.image_preimage_eq_preimage_image_of_isPullback H W))
  let l := SheafOfModules.pushforwardComp (openImmersionStructureMap j) f.toRingCatSheafHom
  let r := SheafOfModules.pushforwardComp g.toRingCatSheafHom (openImmersionStructureMap i)
  refine l ≪≫ SheafOfModules.pushforwardNatIso _ e ≪≫ ?_ ≪≫ r.symm
  apply SheafOfModules.pushforwardCongr
  ext W x
  exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (pullbackSquare_app H W.unop)) x

set_option backward.isDefEq.respectTransparency false in
theorem affine_chart_comparison :
    Specs.SchemeFoundations.AffineModuleOperations.affine_chart_comparison.{u} := by
  intro X Y f hf U hU
  let h := chart_isPullback f hU
  refine ⟨h, ⟨pullbackRestrictComparison h.w.symm⟩, pushforwardRestrictComparison h, ?_⟩
  intro F W
  ext x
  rfl

set_option backward.isDefEq.respectTransparency false in
private def chartSectionsIso {X : Scheme.{u}} {U : X.Opens} (hU : IsAffineOpen U) :
    chart hU ⋙ moduleSpecΓFunctor ≅ sectionsOn X U := by
  let i := hU.fromSpec
  let h : i ''ᵁ ⊤ = U := i.image_top_eq_opensRange.trans hU.opensRange_fromSpec
  let d := (eqToIso h.symm).op
  let γ := Scheme.ΓSpecIso Γ(X, U)
  have htop : (Spec Γ(X, U)).presheaf.map (𝟙 (op (⊤ : (Spec Γ(X, U)).Opens))) =
      𝟙 Γ(Spec Γ(X, U), ⊤) := (Spec Γ(X, U)).presheaf.map_id _
  have hi : (i.appIso ⊤).hom = X.presheaf.map d.hom ≫ γ.inv := by
    rw [Scheme.Hom.appIso_hom']
    -- Both expressions are the restriction of the chart's section map to the top open.
    have topApp : i.appLE U ⊤ hU.fromSpec_preimage_self.ge = γ.inv := by
      rw [Scheme.Hom.appLE, hU.fromSpec_app_self, Category.assoc, ← Functor.map_comp]
      rw [Subsingleton.elim ((eqToHom hU.fromSpec_preimage_self).op ≫ _) (𝟙 _),
        htop, Category.comp_id]
    rw [← topApp, Scheme.Hom.map_appLE]
  have hs : γ.inv ≫ (i.appIso ⊤).inv ≫ X.presheaf.map d.hom = 𝟙 _ := by
    rw [← cancel_mono γ.inv, Category.assoc, Category.assoc, Category.id_comp, ← hi,
      Iso.inv_hom_id, Category.comp_id]
  refine NatIso.ofComponents (fun F => ModuleCat.isoMk
    (F.restrictAppIso i ⊤ ≪≫ F.presheaf.mapIso d) ?_) ?_
  · intro r
    ext s
    change Γ(F.restrict i, ⊤) at s
    change r • F.presheaf.map d.hom ((F.restrictAppIso i ⊤).hom s) =
      F.presheaf.map d.hom ((F.restrictAppIso i ⊤).hom (r • s))
    rw [Scheme.Modules.smul_Spec_def]
    simp only [Opens.leTop, homOfLE_refl, op_id,
      Scheme.Modules.smul_restrictAppIso_hom_apply]
    rw [htop, ConcreteCategory.id_apply, ← d.hom.op_unop, F.map_smul]
    have hr := congrArg (fun f : Γ(X, U) ⟶ Γ(X, U) => f r) hs
    simp only [ConcreteCategory.comp_apply, ConcreteCategory.id_apply] at hr
    rw [d.hom.op_unop, hr]
  · intro F G k
    ext s
    change Γ(F, i ''ᵁ ⊤) at s
    exact congrArg (fun v => v s) (k.mapPresheaf.naturality d.hom).symm

theorem chart_sections : Specs.SchemeFoundations.AffineModuleOperations.chart_sections.{u} := by
  intro X U hU
  exact ⟨chartSectionsIso hU, fun _ _ => rfl⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 700000 in
private def chartTildeIso {X : Scheme.{u}} {U : X.Opens} (hU : IsAffineOpen U) :
    (qcInclusion X ⋙ sectionsOn X U) ⋙ moduleFunctor _ ≅
      qcInclusion X ⋙ chart hU :=
  Functor.isoWhiskerRight (Functor.isoWhiskerLeft (qcInclusion X) (chartSectionsIso hU).symm)
    (moduleFunctor _) ≪≫ NatIso.ofComponents
    (fun F => by
      let M := (chart hU).obj F.obj
      letI : F.obj.IsQuasicoherent := F.property
      letI : M.IsQuasicoherent :=
        Scheme.Modules.isQuasicoherent_restrictFunctor hU.fromSpec F.obj
      let e := asIso M.fromTildeΓ
      exact e)
    (fun {_ _} k =>
      (tilde.adjunction (R := Γ(X, U))).counit.naturality ((qcInclusion X ⋙ chart hU).map k))

private theorem localizing_map {A : CommRingCat.{u}} {F G : (Spec A).Modules}
    (k : F ⟶ G) (hF : IsLocalizing (modulesSpecToSheaf.obj F))
    (hG : IsLocalizing (modulesSpecToSheaf.obj G)) : IsPrincipalLocalizationComparison k := by
  intro a
  let U : (Spec A).Opens := PrimeSpectrum.basicOpen a
  let r : op (⊤ : (Spec A).Opens) ⟶ op U := U.leTop.op
  let m := (modulesSpecToSheaf.obj F).presheaf.map r
  let n := (modulesSpecToSheaf.obj G).presheaf.map r
  let T := (modulesSpecToSheaf.map k).hom
  have h : m ≫ T.app (op U) = T.app (op ⊤) ≫ n := T.naturality r
  refine ⟨hF a, hG a, h, ?_⟩
  intro v hv
  have hm : IsLocalizedModule (.powers a) m.hom := hF a
  have hn : IsLocalizedModule (.powers a) n.hom := hG a
  apply ModuleCat.hom_ext
  apply IsLocalizedModule.linearMap_ext (.powers a) m.hom n.hom
  exact congrArg ModuleCat.Hom.hom (hv.trans h.symm)

private theorem localization_of_iso_to_tilde {A : CommRingCat.{u}} {F : (Spec A).Modules}
    {M : ModuleCat.{u} A} (e : F ≅ tilde M) : IsPrincipalLocalizationComparison e.hom := by
  have h := isLocalizing_tilde M
  exact localizing_map e.hom (isLocalizing_of_iso (modulesSpecToSheaf.mapIso e.symm) h) h

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 500000 in
theorem affine_chart_formulas :
    Specs.SchemeFoundations.AffineModuleOperations.affine_chart_formulas.{u} := by
  intro X Y f hf U hU
  let hV := hU.preimage f
  let h := chart_isPullback f hU
  constructor
  · let e := Functor.isoWhiskerLeft (qcInclusion Y) (pullbackRestrictComparison h.w.symm) ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (chartTildeIso hU).symm _ ≪≫ Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ (pullbackComparison (f.app U))
    exact ⟨e, fun F => localization_of_iso_to_tilde (e.app F)⟩
  · let p := Functor.isoWhiskerLeft (qcInclusion X) (pushforwardRestrictComparison h) ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (chartTildeIso hV).symm _ ≪≫ Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ (pushforwardComparison (f.app U))
    exact ⟨p, fun F => localization_of_iso_to_tilde (p.app F)⟩

theorem principal_open_formulas :
    Specs.SchemeFoundations.AffineModuleOperations.principal_open_formulas.{u} := by
  intro A B φ
  refine ⟨PrimeSpectrum.comap_basicOpen φ.hom,
    ⟨pullbackComparison φ, pullbackComparison_adjunction φ, ?_⟩,
    ⟨pushforwardComparison φ, pushforwardComparison_sections φ, ?_⟩, ?_⟩
  · intro M
    exact localization_of_iso_to_tilde ((pullbackComparison φ).app M)
  · intro N
    exact localization_of_iso_to_tilde ((pushforwardComparison φ).app N)
  · intros
    rfl

theorem principal_chart_ring_map :
    Specs.SchemeFoundations.AffineModuleOperations.principal_chart_ring_map.{u} := by
  intro X Y f hf U hU a
  exact hU.app_basicOpen_eq_away_map f (hU.preimage f) a

end

end SchemeFoundations.AffineModuleOperations
