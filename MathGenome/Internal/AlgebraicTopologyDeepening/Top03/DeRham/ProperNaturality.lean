import MathGenome.Internal.AlgebraicTopologyDeepening.Specs.Top03.DeRham.ProperNaturality
import MathGenome.Internal.AlgebraicTopologyDeepening.Top03.DeRham.OrdinaryIntegration
import MathGenome.Internal.AlgebraicTopologyDeepening.Top03.DeRham.CompactCochains

import MathGenome.Internal.AlgebraicTopologyDeepening.Top03.DeRham.CompactComparison
/-! Conditional derivation of proper naturality for the compact de Rham comparison. -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option linter.style.haveILetI false

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite TopologicalSpace
open SmoothManifolds
open P202Specs.SmoothSingularComparison
open P202Specs.CompactSupport (supportedCochains supportedCohomology cochainInclusion
  intoUnion ofSupport unionComparison)
open Top03Specs.DeRham.CompactCochains
open Top03Specs.DeRham.RelativeCochains (RealCochainComplex)
open _root_.Specs.Top03.DeRham
open _root_.Specs.Top03.DeRham.ProperNaturality

universe u

namespace Top03.DeRham

variable {n m l : ℕ} {M N P : Type u}
  [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace P]

noncomputable def properFormPullback_conditional : FormPullbackType.{u} := @formPullbackValue

noncomputable def properOrdinaryPullback_conditional : OrdinaryPullbackType.{u} :=
  @ordinaryPullbackValue

noncomputable def properSmoothPullback_conditional : SmoothPullbackType.{u} :=
  @smoothPullbackValue

noncomputable def properOrdinaryColimitPullback_conditional : OrdinaryColimitPullbackType.{u} :=
  @ordinaryColimitPullbackValue

noncomputable def properSmoothColimitPullback_conditional : SmoothColimitPullbackType.{u} :=
  @smoothColimitPullbackValue

noncomputable def properCohomologyPullback_conditional : CohomologyPullbackType.{u} :=
  @cohomologyPullbackValue

section Pullbacks

variable (S : Manifold n M) (T : Manifold m N)
  (f : M → N) (hf : MapData.IsSmoothMap S T f) (hp : CompactPreimages f)

private theorem formPullback_inclusion :
    formPullbackValue S T f hf hp ≫ compactFormsInclusionValue S =
      compactFormsInclusionValue T ≫ pullbackFormsValue S T f hf := by
  unfold formPullbackValue compactFormsInclusionValue pullbackFormsValue
  rw [← Functor.map_comp, ← Functor.map_comp]
  apply congrArg extendCochain.map
  apply HomologicalComplex.hom_ext
  intro q
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  exact CompactSupportResults.properPull_field (compactCalculus S) (compactCalculus T) f hf
    (isProper S T f hf hp) _ _ q x

theorem properFormPullback_pointwise_conditional : FormPullbackPointwise.{u} := by
  intro n m M N _ _ S T f hf hp q x
  dsimp only
  have he := congrArg (fun (k : compactFormsValue T ⟶ formsValue S) => k.f (q : ℤ) x)
    (formPullback_inclusion S T f hf hp)
  change (compactFormsInclusionValue S).f (q : ℤ) ((formPullbackValue S T f hf hp).f (q : ℤ) x) =
    (pullbackFormsValue S T f hf).f (q : ℤ) ((compactFormsInclusionValue T).f (q : ℤ) x) at he
  rw [he]
  have hdeg := congrArg (fun (k : (formsValue T).X (q : ℤ) ⟶ _) =>
    k ((compactFormsInclusionValue T).f (q : ℤ) x))
      (extendCochainMap_degree (pullbackChainValue S T f hf) q)
  change (formsDegree S q).hom
      ((pullbackFormsValue S T f hf).f (q : ℤ) ((compactFormsInclusionValue T).f (q : ℤ) x)) =
    (pullbackChainValue S T f hf).map q
      ((formsDegree T q).hom ((compactFormsInclusionValue T).f (q : ℤ) x)) at hdeg
  rw [hdeg]
  exact ⟨pullbackChain_field S T f hf q _, pullbackChain_support S T f hf q _⟩

theorem properCochainPullback_onStage_conditional : CochainPullbackOnStage.{u} := by
  intro n m M N _ _ S T f hf hp K
  constructor
  · apply HomologicalComplex.hom_ext
    intro q
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    exact (congrArg (fun (k : supportedCochains ℝ N K ⟶ ordinaryAbsolute M) => k.f q x)
      (ordinaryStage_inclusion S T f hf hp K)).symm
  · apply HomologicalComplex.hom_ext
    intro q
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    exact (congrArg (fun (k : smoothStage T K ⟶ smoothCochains S) => k.f q x)
      (smoothStage_inclusion S T f hf hp K)).symm

theorem properStagePullback_compatible_conditional : StagePullbackCompatibility.{u} := by
  intro n m M N _ _ S T f hf hp K L h
  exact ⟨ordinaryStage_transition S T f hf hp h, smoothStage_transition S T f hf hp h⟩

theorem properColimitPullback_natural_conditional : ColimitPullbackNaturality.{u} := by
  intro n m M N _ _ S T f hf hp
  constructor
  · apply colimit.hom_ext
    intro K
    simp only [ordinaryColimitPullbackValue, ordinaryUnionComparison, Category.assoc,
      ι_colimMap_assoc, colimit.ι_pre_assoc, colimit.ι_desc, colimit.ι_desc_assoc,
      ordinaryStagePullbacks, ordinaryUnionCocone, Monotone.functor_obj]
    exact (properCochainPullback_onStage_conditional S T f hf hp K).1.symm
  · apply colimit.hom_ext
    intro K
    letI := S.topologicalManifold.hausdorff
    letI := T.topologicalManifold.hausdorff
    change colimit.ι (smoothDiagram T) K ≫ smoothColimitPullbackValue S T f hf hp ≫
      smoothUnionComparison S =
        colimit.ι (smoothDiagram T) K ≫ smoothUnionComparison T ≫ smoothPullbackValue S T f hf hp
    simp only [smoothColimitPullbackValue, smoothUnionComparison, ι_colimMap_assoc,
      colimit.ι_pre_assoc, colimit.ι_desc, colimit.ι_desc_assoc, smoothStagePullbacks,
      smoothUnionCocone, Monotone.functor_obj, Category.assoc]
    exact (properCochainPullback_onStage_conditional S T f hf hp K).2.symm

theorem properCohomologyPullback_onStage_conditional : CohomologyPullbackOnStage.{u} := by
  intro n m M N _ _ S T f hf hp q K x
  unfold cohomologyPullbackValue
  rw [P202.CompactSupport.descend_ofSupport]
  rfl

theorem properCohomologyUnion_natural_conditional : CohomologyUnionNaturality.{u} := by
  intro n m M N _ _ S T f hf hp q
  apply P202.CompactSupport.hom_ext ℝ N q
  intro K
  apply LinearMap.ext
  intro x
  simp only [LinearMap.comp_apply]
  change unionComparison ℝ M q (cohomologyPullbackValue S T f hf hp q (ofSupport ℝ N q K x)) =
    homologyMap (ordinaryPullbackValue S T f hf hp) q (unionComparison ℝ N q (ofSupport ℝ N q K x))
  rw [properCohomologyPullback_onStage_conditional S T f hf hp,
    P202.CompactSupport.unionComparison_ofSupport, P202.CompactSupport.unionComparison_ofSupport]
  have he := congrArg (fun (k : supportedCochains ℝ N K ⟶ ordinaryUnion M) => homologyMap k q x)
    (properCochainPullback_onStage_conditional S T f hf hp K).1
  simp only [homologyMap_comp, ModuleCat.comp_apply] at he
  exact he.symm

end Pullbacks

private theorem ordinaryAbsolute_id (S : Manifold n M) :
    ordinaryAbsolutePullback S S id (smoothId S) = 𝟙 _ := by
  have h : underlyingMap S S id (smoothId S) = 𝟙 (TopCat.of M) := rfl
  change (P202Specs.CohomologyPairs.ordinaryCochainFunctor ℝ ℝ).map
    (underlyingMap S S id (smoothId S)).op = _
  rw [h, op_id]
  exact (P202Specs.CohomologyPairs.ordinaryCochainFunctor ℝ ℝ).map_id _

private theorem smoothAbsolute_id (S : Manifold n M) :
    smoothCochainMap S S id (smoothId S) = 𝟙 _ := by
  unfold smoothCochainMap
  rw [P202.SmoothSingularComparison.smoothOrdinaryMap_id, op_id]
  exact (P202Specs.CohomologyPairs.dualComplexFunctor ℝ ℝ (ComplexShape.down ℤ)).map_id _

private theorem ordinaryAbsolute_comp (S : Manifold n M) (T : Manifold m N) (U : Manifold l P)
    (f : M → N) (g : N → P) (hf : MapData.IsSmoothMap S T f) (hg : MapData.IsSmoothMap T U g) :
    ordinaryAbsolutePullback S U (g ∘ f) (smoothComp hf hg) =
      ordinaryAbsolutePullback T U g hg ≫ ordinaryAbsolutePullback S T f hf := by
  have h : underlyingMap S U (g ∘ f) (smoothComp hf hg) =
      underlyingMap S T f hf ≫ underlyingMap T U g hg := rfl
  change (P202Specs.CohomologyPairs.ordinaryCochainFunctor ℝ ℝ).map
    (underlyingMap S U (g ∘ f) (smoothComp hf hg)).op = _
  rw [h, op_comp, Functor.map_comp]

private theorem smoothAbsolute_comp (S : Manifold n M) (T : Manifold m N) (U : Manifold l P)
    (f : M → N) (g : N → P) (hf : MapData.IsSmoothMap S T f) (hg : MapData.IsSmoothMap T U g) :
    smoothCochainMap S U (g ∘ f) (smoothComp hf hg) =
      smoothCochainMap T U g hg ≫ smoothCochainMap S T f hf := by
  unfold smoothCochainMap
  rw [P202.SmoothSingularComparison.smoothOrdinaryMap_comp S T U f g hf hg (smoothComp hf hg),
    op_comp, Functor.map_comp]

theorem properPullback_id_conditional : PullbackIdentity.{u} := by
  intro n M _ S
  have hf : formPullbackValue S S id (smoothId S) compactPreimages_id = 𝟙 _ := by
    letI := compactFormsInclusion_mono S
    apply (cancel_mono (compactFormsInclusionValue S)).mp
    have hid : pullbackFormsValue S S id (smoothId S) = 𝟙 _ := pullbackForms_id S
    rw [formPullback_inclusion, hid, Category.comp_id, Category.id_comp]
  have ho : ordinaryPullbackValue S S id (smoothId S) compactPreimages_id = 𝟙 _ := by
    apply HomologicalComplex.hom_ext
    intro q
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    exact congrArg (fun (k : ordinaryAbsolute M ⟶ ordinaryAbsolute M) => k.f q x.val)
      (ordinaryAbsolute_id S)
  have hs : smoothPullbackValue S S id (smoothId S) compactPreimages_id = 𝟙 _ := by
    apply HomologicalComplex.hom_ext
    intro q
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    exact congrArg (fun (k : smoothCochains S ⟶ smoothCochains S) => k.f q x.val)
      (smoothAbsolute_id S)
  refine ⟨hf, ho, hs, fun q => ?_⟩
  apply LinearMap.ext
  intro x
  apply (P202.CompactSupport.unionEquiv ℝ M q).injective
  have he := congrArg (fun k => k x)
    (properCohomologyUnion_natural_conditional S S id (smoothId S) compactPreimages_id q)
  rw [ho, homologyMap_id] at he
  exact he

theorem properPullback_comp_conditional : PullbackComposition.{u} := by
  intro n m l M N P _ _ _ S T U f g hf hg hpf hpg
  have hF : formPullbackValue S U (g ∘ f) (smoothComp hf hg) (compactPreimages_comp hpf hpg) =
      formPullbackValue T U g hg hpg ≫ formPullbackValue S T f hf hpf := by
    letI := compactFormsInclusion_mono S
    apply (cancel_mono (compactFormsInclusionValue S)).mp
    have hcomp : pullbackFormsValue S U (g ∘ f) (smoothComp hf hg) =
        pullbackFormsValue T U g hg ≫ pullbackFormsValue S T f hf := pullbackForms_comp S T U f g hf hg
    rw [formPullback_inclusion, Category.assoc, formPullback_inclusion, ← Category.assoc,
      formPullback_inclusion, Category.assoc, hcomp]
  have ho : ordinaryPullbackValue S U (g ∘ f) (smoothComp hf hg) (compactPreimages_comp hpf hpg) =
      ordinaryPullbackValue T U g hg hpg ≫ ordinaryPullbackValue S T f hf hpf := by
    apply HomologicalComplex.hom_ext
    intro q
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    exact congrArg (fun (k : ordinaryAbsolute P ⟶ ordinaryAbsolute M) => k.f q x.val)
      (ordinaryAbsolute_comp S T U f g hf hg)
  have hs : smoothPullbackValue S U (g ∘ f) (smoothComp hf hg) (compactPreimages_comp hpf hpg) =
      smoothPullbackValue T U g hg hpg ≫ smoothPullbackValue S T f hf hpf := by
    apply HomologicalComplex.hom_ext
    intro q
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    exact congrArg (fun (k : smoothCochains U ⟶ smoothCochains S) => k.f q x.val)
      (smoothAbsolute_comp S T U f g hf hg)
  refine ⟨hF, ho, hs, fun q => ?_⟩
  apply LinearMap.ext
  intro x
  apply (P202.CompactSupport.unionEquiv ℝ M q).injective
  have h₁ := congrArg (fun k => k x)
    (properCohomologyUnion_natural_conditional S U (g ∘ f) (smoothComp hf hg)
      (compactPreimages_comp hpf hpg) q)
  have h₂ := congrArg (fun k => k (cohomologyPullbackValue T U g hg hpg q x))
    (properCohomologyUnion_natural_conditional S T f hf hpf q)
  have h₃ := congrArg (fun k => k x)
    (properCohomologyUnion_natural_conditional T U g hg hpg q)
  rw [ho, homologyMap_comp] at h₁
  exact h₁.trans ((congrArg (homologyMap (ordinaryPullbackValue S T f hf hpf) q) h₃.symm).trans h₂.symm)

theorem properColimitPullback_id_conditional : ColimitPullbackIdentity.{u} := by
  intro n M _ S
  letI := S.topologicalManifold.hausdorff
  obtain ⟨_, ho, hs, _⟩ := properPullback_id_conditional S
  obtain ⟨hco, hcs⟩ := properColimitPullback_natural_conditional S S id (smoothId S) compactPreimages_id
  constructor
  · haveI : IsIso (ordinaryUnionComparison M) := (CompactCochains.ordinary_union_identification M).1
    apply (cancel_mono (ordinaryUnionComparison M)).mp
    rw [hco, ho, Category.comp_id, Category.id_comp]
  · haveI : IsIso (smoothCompactUnionComparison S) := (CompactCochains.smooth_union_identification S).1
    apply (cancel_mono (smoothCompactUnionComparison S)).mp
    rw [hcs, hs, Category.comp_id, Category.id_comp]

theorem properColimitPullback_comp_conditional : ColimitPullbackComposition.{u} := by
  intro n m l M N P _ _ _ S T U f g hf hg hpf hpg
  letI := S.topologicalManifold.hausdorff
  obtain ⟨_, ho, hs, _⟩ := properPullback_comp_conditional S T U f g hf hg hpf hpg
  obtain ⟨hof, hsf⟩ := properColimitPullback_natural_conditional S T f hf hpf
  obtain ⟨hog, hsg⟩ := properColimitPullback_natural_conditional T U g hg hpg
  obtain ⟨hoc, hsc⟩ := properColimitPullback_natural_conditional S U (g ∘ f) (smoothComp hf hg)
    (compactPreimages_comp hpf hpg)
  constructor
  · haveI : IsIso (ordinaryUnionComparison M) := (CompactCochains.ordinary_union_identification M).1
    apply (cancel_mono (ordinaryUnionComparison M)).mp
    rw [hoc, ho, Category.assoc, hof, ← Category.assoc (ordinaryColimitPullbackValue T U g hg hpg),
      hog, Category.assoc]
  · haveI : IsIso (smoothCompactUnionComparison S) := (CompactCochains.smooth_union_identification S).1
    apply (cancel_mono (smoothCompactUnionComparison S)).mp
    rw [hsc, hs, Category.assoc, hsf, ← Category.assoc (smoothColimitPullbackValue T U g hg hpg),
      hsg, Category.assoc]

theorem properCompactIntegration_natural_conditional : CompactIntegrationNaturality.{u} := by
  intro n m M N _ _ S T f hf hp hS hT
  have he :
      formPullbackValue S T f hf hp ≫ compactFormsInclusionValue S ≫ ordinaryIntegrationValue S =
        (compactFormsInclusionValue T ≫ ordinaryIntegrationValue T) ≫ smoothCochainMap S T f hf := by
    rw [← Category.assoc, formPullback_inclusion, Category.assoc,
      ordinaryIntegration_natural S T f hf, Category.assoc]
  apply HomologicalComplex.hom_ext
  intro q
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  exact congrArg (fun (k : compactFormsValue T ⟶ smoothCochains S) => k.f q x) he

theorem properCompactRestriction_natural_conditional : CompactRestrictionNaturality.{u} := by
  intro n m M N _ _ S T f hf hp hS hT
  apply HomologicalComplex.hom_ext
  intro q
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  exact congrArg (fun (k : ordinaryAbsolute N ⟶ smoothCochains S) => k.f q x.val)
    (P202.SmoothSingularComparison.restriction_natural S T f hf)

private theorem comparison_characterization (S : Manifold n M)
    (hI : IntegrationHasCompactSupport S) (hρ : RestrictionPreservesCompactSupport S)
    (q : ℤ) (hIq : QuasiIso (compactIntegrationValue S hI))
    (hρq : QuasiIso (compactRestrictionValue S hρ)) (x : (compactFormsValue S).homology q) :
    homologyMap (compactRestrictionValue S hρ) q
        (P202.CompactSupport.unionEquiv ℝ M q (compactDeRhamEquivValue S hI hρ q hIq hρq x)) =
      homologyMap (compactIntegrationValue S hI) q x := by
  letI := hIq
  letI := hρq
  let i := (asIso (homologyMap (compactIntegrationValue S hI) q)).toLinearEquiv
  let r := (asIso (homologyMap (compactRestrictionValue S hρ) q)).toLinearEquiv
  let e := P202.CompactSupport.unionEquiv ℝ M q
  change r (e (e.symm (r.symm (i x)))) = i x
  rw [e.apply_symm_apply, r.apply_symm_apply]

/-- Proper naturality using the fixed comparison and its quasi-isomorphism data. -/
theorem properNaturality_conditional (comparison : CompactDeRhamComparison.{u}) :
    ProperNaturalityStatement.{u} := by
  intro n m M N _ _ S T f hf hp
  obtain ⟨hIS, hρS, hIqS, hρqS, _⟩ := comparison S
  obtain ⟨hIT, hρT, hIqT, hρqT, _⟩ := comparison T
  refine ⟨hIS, hIT, hρS, hρT, hIqS, hIqT, hρqS, hρqT, fun q => ?_⟩
  letI := hρqS
  apply LinearMap.ext
  intro x
  apply (P202.CompactSupport.unionEquiv ℝ M q).injective
  apply (asIso (homologyMap (compactRestrictionValue S hρS) q)).toLinearEquiv.injective
  let φS := compactDeRhamEquivValue S hIS hρS q hIqS hρqS
  let φT := compactDeRhamEquivValue T hIT hρT q hIqT hρqT
  let eS := P202.CompactSupport.unionEquiv ℝ M q
  let eT := P202.CompactSupport.unionEquiv ℝ N q
  let form := homologyMap (formPullbackValue S T f hf hp) q
  let ord := homologyMap (ordinaryPullbackValue S T f hf hp) q
  let sm := homologyMap (smoothPullbackValue S T f hf hp) q
  let intS := homologyMap (compactIntegrationValue S hIS) q
  let intT := homologyMap (compactIntegrationValue T hIT) q
  let resS := homologyMap (compactRestrictionValue S hρS) q
  let resT := homologyMap (compactRestrictionValue T hρT) q
  let sing := cohomologyPullbackValue S T f hf hp q
  change resS (eS (φS (form x))) = resS (eS (sing (φT x)))
  have hI : intS (form x) = sm (intT x) := by
    have he := congrArg (fun (k : compactFormsValue T ⟶ smoothCompactUnion S) => homologyMap k q x)
      (properCompactIntegration_natural_conditional S T f hf hp hIS hIT)
    simpa only [homologyMap_comp, ModuleCat.comp_apply] using he
  have hρ : resS (ord (eT (φT x))) = sm (resT (eT (φT x))) := by
    have he := congrArg (fun (k : ordinaryUnion N ⟶ smoothCompactUnion S) =>
      homologyMap k q (eT (φT x))) (properCompactRestriction_natural_conditional S T f hf hp hρS hρT)
    simpa only [homologyMap_comp, ModuleCat.comp_apply] using he
  have he : eS (sing (φT x)) = ord (eT (φT x)) := by
    exact congrArg (fun k => k (φT x)) (properCohomologyUnion_natural_conditional S T f hf hp q)
  calc
    resS (eS (φS (form x))) = intS (form x) := comparison_characterization S hIS hρS q hIqS hρqS _
    _ = sm (intT x) := hI
    _ = sm (resT (eT (φT x))) :=
      congrArg sm (comparison_characterization T hIT hρT q hIqT hρqT x).symm
    _ = resS (ord (eT (φT x))) := hρ.symm
    _ = resS (eS (sing (φT x))) := congrArg resS he.symm

end Top03.DeRham

universe v8_closure_fcda090cf14476b0_u0
theorem _root_.«Top03».«DeRham».«properCochainPullback_onStage» : _root_.«Specs».«Top03».«DeRham».«ProperNaturality».«CochainPullbackOnStage».{v8_closure_fcda090cf14476b0_u0} :=
  @_root_.«Top03».«DeRham».«properCochainPullback_onStage_conditional».{v8_closure_fcda090cf14476b0_u0}
def _root_.«Top03».«DeRham».«properCohomologyPullback» : _root_.«Specs».«Top03».«DeRham».«ProperNaturality».«CohomologyPullbackType».{v8_closure_fcda090cf14476b0_u0} :=
  @_root_.«Top03».«DeRham».«properCohomologyPullback_conditional».{v8_closure_fcda090cf14476b0_u0}
theorem _root_.«Top03».«DeRham».«properCohomologyPullback_onStage» : _root_.«Specs».«Top03».«DeRham».«ProperNaturality».«CohomologyPullbackOnStage».{v8_closure_fcda090cf14476b0_u0} :=
  @_root_.«Top03».«DeRham».«properCohomologyPullback_onStage_conditional».{v8_closure_fcda090cf14476b0_u0}
theorem _root_.«Top03».«DeRham».«properCohomologyUnion_natural» : _root_.«Specs».«Top03».«DeRham».«ProperNaturality».«CohomologyUnionNaturality».{v8_closure_fcda090cf14476b0_u0} :=
  @_root_.«Top03».«DeRham».«properCohomologyUnion_natural_conditional».{v8_closure_fcda090cf14476b0_u0}
theorem _root_.«Top03».«DeRham».«properColimitPullback_comp» : _root_.«Specs».«Top03».«DeRham».«ProperNaturality».«ColimitPullbackComposition».{v8_closure_fcda090cf14476b0_u0} :=
  @_root_.«Top03».«DeRham».«properColimitPullback_comp_conditional».{v8_closure_fcda090cf14476b0_u0}
theorem _root_.«Top03».«DeRham».«properColimitPullback_id» : _root_.«Specs».«Top03».«DeRham».«ProperNaturality».«ColimitPullbackIdentity».{v8_closure_fcda090cf14476b0_u0} :=
  @_root_.«Top03».«DeRham».«properColimitPullback_id_conditional».{v8_closure_fcda090cf14476b0_u0}
theorem _root_.«Top03».«DeRham».«properColimitPullback_natural» : _root_.«Specs».«Top03».«DeRham».«ProperNaturality».«ColimitPullbackNaturality».{v8_closure_fcda090cf14476b0_u0} :=
  @_root_.«Top03».«DeRham».«properColimitPullback_natural_conditional».{v8_closure_fcda090cf14476b0_u0}
theorem _root_.«Top03».«DeRham».«properCompactIntegration_natural» : _root_.«Specs».«Top03».«DeRham».«ProperNaturality».«CompactIntegrationNaturality».{v8_closure_fcda090cf14476b0_u0} :=
  @_root_.«Top03».«DeRham».«properCompactIntegration_natural_conditional».{v8_closure_fcda090cf14476b0_u0}
theorem _root_.«Top03».«DeRham».«properCompactRestriction_natural» : _root_.«Specs».«Top03».«DeRham».«ProperNaturality».«CompactRestrictionNaturality».{v8_closure_fcda090cf14476b0_u0} :=
  @_root_.«Top03».«DeRham».«properCompactRestriction_natural_conditional».{v8_closure_fcda090cf14476b0_u0}
def _root_.«Top03».«DeRham».«properFormPullback» : _root_.«Specs».«Top03».«DeRham».«ProperNaturality».«FormPullbackType».{v8_closure_fcda090cf14476b0_u0} :=
  @_root_.«Top03».«DeRham».«properFormPullback_conditional».{v8_closure_fcda090cf14476b0_u0}
theorem _root_.«Top03».«DeRham».«properFormPullback_pointwise» : _root_.«Specs».«Top03».«DeRham».«ProperNaturality».«FormPullbackPointwise».{v8_closure_fcda090cf14476b0_u0} :=
  @_root_.«Top03».«DeRham».«properFormPullback_pointwise_conditional».{v8_closure_fcda090cf14476b0_u0}
theorem _root_.«Top03».«DeRham».«properNaturality» : _root_.«Specs».«Top03».«DeRham».«ProperNaturality».«ProperNaturalityStatement».{v8_closure_fcda090cf14476b0_u0} :=
  @_root_.«Top03».«DeRham».«properNaturality_conditional».{v8_closure_fcda090cf14476b0_u0} (@_root_.«Top03».«DeRham».«compactDeRhamComparison».{v8_closure_fcda090cf14476b0_u0})
def _root_.«Top03».«DeRham».«properOrdinaryColimitPullback» : _root_.«Specs».«Top03».«DeRham».«ProperNaturality».«OrdinaryColimitPullbackType».{v8_closure_fcda090cf14476b0_u0} :=
  @_root_.«Top03».«DeRham».«properOrdinaryColimitPullback_conditional».{v8_closure_fcda090cf14476b0_u0}
def _root_.«Top03».«DeRham».«properOrdinaryPullback» : _root_.«Specs».«Top03».«DeRham».«ProperNaturality».«OrdinaryPullbackType».{v8_closure_fcda090cf14476b0_u0} :=
  @_root_.«Top03».«DeRham».«properOrdinaryPullback_conditional».{v8_closure_fcda090cf14476b0_u0}
theorem _root_.«Top03».«DeRham».«properPullback_comp» : _root_.«Specs».«Top03».«DeRham».«ProperNaturality».«PullbackComposition».{v8_closure_fcda090cf14476b0_u0} :=
  @_root_.«Top03».«DeRham».«properPullback_comp_conditional».{v8_closure_fcda090cf14476b0_u0}
theorem _root_.«Top03».«DeRham».«properPullback_id» : _root_.«Specs».«Top03».«DeRham».«ProperNaturality».«PullbackIdentity».{v8_closure_fcda090cf14476b0_u0} :=
  @_root_.«Top03».«DeRham».«properPullback_id_conditional».{v8_closure_fcda090cf14476b0_u0}
def _root_.«Top03».«DeRham».«properSmoothColimitPullback» : _root_.«Specs».«Top03».«DeRham».«ProperNaturality».«SmoothColimitPullbackType».{v8_closure_fcda090cf14476b0_u0} :=
  @_root_.«Top03».«DeRham».«properSmoothColimitPullback_conditional».{v8_closure_fcda090cf14476b0_u0}
def _root_.«Top03».«DeRham».«properSmoothPullback» : _root_.«Specs».«Top03».«DeRham».«ProperNaturality».«SmoothPullbackType».{v8_closure_fcda090cf14476b0_u0} :=
  @_root_.«Top03».«DeRham».«properSmoothPullback_conditional».{v8_closure_fcda090cf14476b0_u0}
theorem _root_.«Top03».«DeRham».«properStagePullback_compatible» : _root_.«Specs».«Top03».«DeRham».«ProperNaturality».«StagePullbackCompatibility».{v8_closure_fcda090cf14476b0_u0} :=
  @_root_.«Top03».«DeRham».«properStagePullback_compatible_conditional».{v8_closure_fcda090cf14476b0_u0}
