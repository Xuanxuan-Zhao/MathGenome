import MathGenome.Internal.AlgebraicTopologyDeepening.Specs.Top03.DeRham.CompactComparison
import MathGenome.Internal.AlgebraicTopologyDeepening.Specs.Top03.DeRham.CompactFormsCone
import MathGenome.Internal.AlgebraicTopologyDeepening.Specs.Top03.DeRham.RelativeComparison
import MathGenome.Internal.AlgebraicTopologyDeepening.Top03.DeRham.CompactCochains
import MathGenome.Internal.AlgebraicTopologyDeepening.Top03.DeRham.ConeKernel
import MathGenome.Internal.AlgebraicTopologyDeepening.Top03.DeRham.FilteredCohomology
import MathGenome.Internal.AlgebraicTopologyDeepening.Top03.DeRham.OrdinaryIntegration

import MathGenome.Internal.AlgebraicTopologyDeepening.Top03.DeRham.CompactFormsCone
import MathGenome.Internal.AlgebraicTopologyDeepening.Top03.DeRham.RelativeComparison
/-! The compact comparison via the two relative cone diagrams. -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false

open CategoryTheory CategoryTheory.Limits HomologicalComplex TopologicalSpace Opposite
open SmoothManifolds P202.DeRhamComparison
open P202Specs.DeRhamComparison P202Specs.SmoothSingularComparison
open Specs.Top03.DeRham
open Top03Specs.DeRham.CompactCochains
open Top03Specs.DeRham.RelativeCochains
  (smoothOpenRestriction smoothRow relativeComparison ordinaryPullback openPair)

namespace Top03.DeRham

open ExactComparisonSpec (relativeCone relativeConeMap)

universe u
variable {n : ℕ} {M : Type u} [TopologicalSpace M]

private theorem compactForm_has_support (S : Manifold n M) (q : ℕ)
    (x : (compactFormsValue S).X (q : ℤ)) :
    ∃ K : Compacts M, ModelData.sectionSupport
      ((formsDegree S q).hom ((compactFormsInclusionValue S).f (q : ℤ) x)).val ⊆ (K : Set M) := by
  let ω := (formsDegree S q).hom ((compactFormsInclusionValue S).f (q : ℤ) x)
  exact ⟨⟨ModelData.sectionSupport ω.val, (compactFormsInclusion_range S q ω).mpr ⟨x, rfl⟩⟩,
    Set.Subset.rfl⟩

private theorem compactForms_negative (S : Manifold n M) (j : ℤ) (hj : j < 0) :
    IsZero ((compactFormsValue S).X j) :=
  (moduleCochain (compactCalculus S).complex).isZero_extend_X
    ComplexShape.embeddingUpNat j (by intro q; change (q : ℤ) ≠ j; omega)

private theorem integrated_restriction_zero (S : Manifold n M) (K : Compacts M)
    (h : IntegrationSquare S (compactComplementValue S K)) (q : ℤ) (a : (formsValue S).X q)
    (ha : (restrictToCompactComplement S K).f q a = 0) :
    (smoothOpenRestriction S (compactComplementValue S K)).f q
      ((ordinaryIntegrationValue S).f q a) = 0 := by
  have e := congrArg (fun g => g.f q a) h
  exact e.symm.trans (by
    change (ordinaryIntegrationValue (openManifold S _)).f q
      ((restrictToCompactComplement S K).f q a) = 0
    rw [ha, map_zero])

theorem compactIntegration_atSupport_conditional
    (hsquare : RelativeIntegrationSquare.{u}) (hrep : CompactFormsToConeRepresentative.{u})
    (hcone : RelativeFormsConeColimit.{u}) (hquasi : CompactFormsToConeQuasiIso.{u}) :
    CompactIntegrationAtSupport.{u} := by
  intro n M _ S K q x
  dsimp only
  intro hx
  obtain ⟨laws, _⟩ := hcone S
  obtain ⟨h, _⟩ := hquasi S
  exact integrated_restriction_zero S K (hsquare S _) (q : ℤ) _
    (hrep S laws h K q x hx).1

private theorem compactIntegration_support_of_atSupport (hat : CompactIntegrationAtSupport.{u}) :
    CompactIntegrationSupport.{u} := by
  intro n M _ S q x
  letI := S.topologicalManifold.hausdorff
  change (ordinaryIntegrationValue S).f q ((compactFormsInclusionValue S).f q x) ∈
    smoothUnionModule S q
  cases q with
  | ofNat q =>
    obtain ⟨K, hK⟩ := compactForm_has_support S q x
    exact (CompactCochains.smooth_union_kernel S (q : ℤ) _).mpr ⟨K, hat S K q x hK⟩
  | negSucc q =>
    haveI := ModuleCat.subsingleton_of_isZero
      (compactForms_negative S (.negSucc q) (Int.negSucc_lt_zero q))
    rw [Subsingleton.elim x 0, map_zero, map_zero]
    exact Submodule.zero_mem _

theorem compactIntegration_support_conditional
    (hsquare : RelativeIntegrationSquare.{u}) (hrep : CompactFormsToConeRepresentative.{u})
    (hcone : RelativeFormsConeColimit.{u}) (hquasi : CompactFormsToConeQuasiIso.{u}) :
    CompactIntegrationSupport.{u} :=
  compactIntegration_support_of_atSupport
    (compactIntegration_atSupport_conditional hsquare hrep hcone hquasi)

private theorem relativeComparison_inclusion (S : Manifold n M) (K : Compacts M) :
    letI := S.topologicalManifold.hausdorff
    relativeComparison S (compactComplementValue S K) ≫ smoothInclusion S K =
      P202Specs.CompactSupport.cochainInclusion ℝ M K ≫ restriction S := by
  letI := S.topologicalManifold.hausdorff
  exact (comparison_rows S (compactComplementValue S K)).1

theorem compactRestriction_support_conditional : CompactRestrictionSupport.{u} := by
  intro n M _ S q x
  letI := S.topologicalManifold.hausdorff
  obtain ⟨K, r, hr⟩ := x.property
  apply (smoothMemUnion S q _).mpr
  refine ⟨(K : Compacts M), (relativeComparison S (compactComplementValue S K)).f q r, ?_⟩
  change ((relativeComparison S (compactComplementValue S K) ≫ smoothInclusion S K).f q) r =
    (restriction S).f q x.val
  rw [relativeComparison_inclusion]
  exact congrArg ((restriction S).f q) hr

noncomputable def compactIntegration_conditional : CompactIntegrationType.{u} :=
  compactIntegrationValue

noncomputable def compactRestriction_conditional : CompactRestrictionType.{u} :=
  compactRestrictionValue

theorem compactIntegration_evaluation_conditional : CompactIntegrationEvaluation.{u} := by
  intro n M _ S h q x σ
  let a := (compactFormsInclusionValue S).f (q : ℤ) x
  change evaluateSmoothCochain S ((ordinaryIntegrationValue S).f (q : ℤ) a) σ = _
  have he := congrArg (fun f => f a) (formsDegree S q).hom_inv_id
  change (formsDegree S q).inv ((formsDegree S q).hom a) = a at he
  rw [← he]
  simpa only [Iso.hom_inv_id_apply] using
    (ordinaryIntegration_evaluation S q ((formsDegree S q).hom a) σ)

theorem compactRestriction_evaluation_conditional : CompactRestrictionEvaluation.{u} := by
  intro n M _ S h q x σ
  exact evaluateSmoothCochain_restriction S x.val σ

theorem compactRestriction_onStage_conditional : CompactRestrictionOnStage.{u} := by
  intro n M _ S h K
  letI := S.topologicalManifold.hausdorff
  ext q x
  apply Subtype.ext
  change ((P202Specs.CompactSupport.cochainInclusion ℝ M K ≫ restriction S).f q) x =
    ((relativeComparison S (compactComplementValue S K) ≫ smoothInclusion S K).f q) x
  rw [relativeComparison_inclusion]
  rfl

private def relativeRestrictionOnSupports (S : Manifold n M)
    (hnested : RelativeComparisonsNested.{u}) :
    letI := S.topologicalManifold.hausdorff
    ordinaryDiagram M ⟶ smoothDiagram S := by
  letI := S.topologicalManifold.hausdorff
  refine { app := fun K => relativeComparison S (compactComplementValue S K), naturality := ?_ }
  intro K L f
  obtain ⟨_, _, _, h⟩ := hnested S K L f.le
  exact h

theorem compactRestriction_quasiIso_conditional
    (hnested : RelativeComparisonsNested.{u}) (hquasi : RelativeComparisonQuasiIso.{u}) :
    CompactRestrictionQuasiIso.{u} := by
  intro n M _ S
  letI := S.topologicalManifold.hausdorff
  let h := compactRestriction_support_conditional S
  refine ⟨h, ?_⟩
  let η := relativeRestrictionOnSupports S hnested
  have hη : QuasiIso (colimMap η) :=
    FilteredCohomology.colimitQuasiIso η (fun K => hquasi S K)
  have ho := (CompactCochains.ordinary_union_identification M).1
  have hs := (CompactCochains.smooth_union_identification S).1
  have e : ordinaryUnionComparison M ≫ compactRestrictionValue S h =
      colimMap η ≫ smoothUnionComparison S := by
    apply colimit.hom_ext
    intro K
    rw [ι_colimMap_assoc]
    change colimit.ι (ordinaryDiagram M) K ≫
      colimit.desc (ordinaryDiagram M) (ordinaryUnionCocone M) ≫ compactRestrictionValue S h =
      η.app K ≫ (colimit.ι (smoothDiagram S) K ≫
        colimit.desc (smoothDiagram S) (smoothUnionCocone S))
    rw [colimit.ι_desc_assoc, colimit.ι_desc]
    exact compactRestriction_onStage_conditional S h K
  apply (quasiIso_iff_comp_left (ordinaryUnionComparison M) _).mp
  rw [e]
  infer_instance

noncomputable def compactDeRhamEquiv_conditional : CompactDeRhamEquivType.{u} :=
  compactDeRhamEquivValue

private abbrev smoothComplementMap (S : Manifold n M) {K L : Compacts M} (h : K ≤ L) :=
  smoothCochainMap (openManifold S (compactComplementValue S L))
    (openManifold S (compactComplementValue S K))
    (openInclusionMap _ _ (Set.compl_subset_compl.mpr h))
    (openInclusionMap_smooth S _ _ (Set.compl_subset_compl.mpr h))

private theorem smoothComplementMap_id (S : Manifold n M) (K : Compacts M) :
    smoothComplementMap S (le_rfl : K ≤ K) = 𝟙 _ := by
  unfold smoothComplementMap smoothCochainMap
  let T := openManifold S (compactComplementValue S K)
  change (P202Specs.CohomologyPairs.dualComplexFunctor ℝ ℝ (ComplexShape.down ℤ)).map
    (smoothOrdinaryMap T T id (Top03.DeRham.smoothId T)).op = _
  rw [P202.SmoothSingularComparison.smoothOrdinaryMap_id]
  exact (P202Specs.CohomologyPairs.dualComplexFunctor ℝ ℝ (ComplexShape.down ℤ)).map_id _

private theorem smoothComplementMap_comp (S : Manifold n M) {K L H : Compacts M}
    (h : K ≤ L) (k : L ≤ H) :
    smoothComplementMap S (h.trans k) = smoothComplementMap S h ≫ smoothComplementMap S k := by
  let U := compactComplementValue S K
  let V := compactComplementValue S L
  let W := compactComplementValue S H
  let hVU : V ≤ U := Set.compl_subset_compl.mpr h
  let hWV : W ≤ V := Set.compl_subset_compl.mpr k
  have hm := P202.SmoothSingularComparison.smoothOrdinaryMap_comp
    (openManifold S W) (openManifold S V) (openManifold S U)
    (openInclusionMap V W hWV) (openInclusionMap U V hVU)
    (openInclusionMap_smooth S V W hWV) (openInclusionMap_smooth S U V hVU)
    (show MapData.IsSmoothMap (openManifold S W) (openManifold S U)
        (openInclusionMap U V hVU ∘ openInclusionMap V W hWV) from
      openInclusionMap_smooth S U W (hWV.trans hVU))
  unfold smoothComplementMap smoothCochainMap
  rw [show smoothOrdinaryMap (openManifold S W) (openManifold S U)
      (openInclusionMap U W (hWV.trans hVU)) (openInclusionMap_smooth S U W (hWV.trans hVU)) =
      _ from hm, op_comp, Functor.map_comp]

private abbrev smoothRestrictionAt (S : Manifold n M) (K : Compacts M) :=
  smoothOpenRestriction S (compactComplementValue S K)

private theorem smoothRestrictionAt_nested (S : Manifold n M)
    (hnested : RelativeComparisonsNested.{u}) {K L : Compacts M} (h : K ≤ L) :
    smoothRestrictionAt S K ≫ smoothComplementMap S h =
      𝟙 (smoothCochains S) ≫ smoothRestrictionAt S L := by
  obtain ⟨_, hs, _, _⟩ := hnested S K L h
  exact hs

private def smoothConeDiagram (S : Manifold n M) (hnested : RelativeComparisonsNested.{u}) :
    Compacts M ⥤ RealCochain.{u} where
  obj K := relativeCone (smoothRestrictionAt S K)
  map {K L} f := relativeConeMap _ _ (𝟙 (smoothCochains S)) (smoothComplementMap S f.le)
    (smoothRestrictionAt_nested S hnested f.le)
  map_id K := by
    ext q x
    change (x.1, (smoothComplementMap S (le_rfl : K ≤ K)).f (q + (-1)) x.2) = x
    rw [smoothComplementMap_id]
    rfl
  map_comp {K L H} f g := by
    ext q x
    change (x.1, (smoothComplementMap S (f.le.trans g.le)).f (q + (-1)) x.2) =
      (x.1, (smoothComplementMap S g.le).f (q + (-1))
        ((smoothComplementMap S f.le).f (q + (-1)) x.2))
    rw [smoothComplementMap_comp S f.le g.le]
    rfl

private def relativeIntegrationOnSupports (S : Manifold n M) (laws : RelativeFormsConeLaws S)
    (hsquare : RelativeIntegrationSquare.{u}) (hnested : RelativeComparisonsNested.{u}) :
    relativeFormsConeDiagram S laws ⟶ smoothConeDiagram S hnested where
  app K := coneIntegration S (compactComplementValue S K) (hsquare S _)
  naturality {K L} f := by
    obtain ⟨_, _, h, _⟩ := hnested S K L f.le
    exact h (hsquare S _) (hsquare S _)

private def smoothKernelToConeOnSupports (S : Manifold n M) (hnested : RelativeComparisonsNested.{u}) :
    letI := S.topologicalManifold.hausdorff
    smoothDiagram S ⟶ smoothConeDiagram S hnested := by
  letI := S.topologicalManifold.hausdorff
  refine { app := fun K => kernelToRelativeCone (smoothRestrictionAt S K), naturality := ?_ }
  intro K L f
  let hs := smoothRestrictionAt_nested S hnested f.le
  have hk : smoothTransition S f.le =
      kernel.map (smoothRestrictionAt S K) (smoothRestrictionAt S L)
        (𝟙 (smoothCochains S)) (smoothComplementMap S f.le) hs := by
    apply (cancel_mono (smoothInclusion S L)).mp
    rw [smoothTransition_inclusion]
    change kernel.ι (smoothRestrictionAt S K) = _ ≫ kernel.ι (smoothRestrictionAt S L)
    rw [kernel.lift_ι, Category.comp_id]
  change smoothTransition S f.le ≫ kernelToRelativeCone (smoothRestrictionAt S L) =
    kernelToRelativeCone (smoothRestrictionAt S K) ≫
      relativeConeMap _ _ (𝟙 (smoothCochains S)) (smoothComplementMap S f.le) hs
  rw [hk]
  exact kernelToRelativeCone_natural _ _ _ _ hs

private theorem smooth_kernel_representative (S : Manifold n M) (K : Compacts M) (q : ℤ)
    (c : (smoothCochains S).X q) (h : (smoothRestrictionAt S K).f q c = 0) :
    letI := S.topologicalManifold.hausdorff
    ∃ r : (smoothRelative S K).X q, (smoothInclusion S K).f q r = c := by
  letI := S.topologicalManifold.hausdorff
  let E := (smoothRow S (compactComplementValue S K)).map (eval _ _ q)
  have hex : E.Exact := (smooth_exact S (compactComplementValue S K) q).exact
  exact (ShortComplex.moduleCat_exact_iff E).mp hex c h

private theorem integration_limit_triangle (S : Manifold n M)
    (laws : RelativeFormsConeLaws S) (hc : IsColimit (relativeFormsConeCocone S laws))
    (hsquare : RelativeIntegrationSquare.{u}) (hnested : RelativeComparisonsNested.{u})
    (hrep : CompactFormsToConeRepresentative.{u})
    (h : compactFormsInclusionValue S ≫ restrictAtInfinityValue S = 0)
    (hi : IntegrationHasCompactSupport S) :
    letI := S.topologicalManifold.hausdorff
    letI := (CompactCochains.smooth_union_identification S).1
    let e := hc.coconePointUniqueUpToIso (colimit.isColimit (relativeFormsConeDiagram S laws))
    compactFormsToConeValue S h ≫ (e.hom ≫ colimMap (relativeIntegrationOnSupports S laws hsquare hnested)) =
      compactIntegrationValue S hi ≫
        (inv (smoothUnionComparison S) ≫ colimMap (smoothKernelToConeOnSupports S hnested)) := by
  letI := S.topologicalManifold.hausdorff
  letI := (CompactCochains.smooth_union_identification S).1
  let F := relativeFormsConeDiagram S laws
  let G := smoothConeDiagram S hnested
  let e := hc.coconePointUniqueUpToIso (colimit.isColimit F)
  let η := relativeIntegrationOnSupports S laws hsquare hnested
  let κ := smoothKernelToConeOnSupports S hnested
  let aMap := e.hom ≫ colimMap η
  let bMap := inv (smoothUnionComparison S) ≫ colimMap κ
  change compactFormsToConeValue S h ≫ aMap = compactIntegrationValue S hi ≫ bMap
  apply HomologicalComplex.hom_ext
  intro j
  cases j with
  | negSucc q =>
    exact (compactForms_negative S (.negSucc q) (Int.negSucc_lt_zero q)).eq_of_src _ _
  | ofNat q =>
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    obtain ⟨K, hK⟩ := compactForm_has_support S q x
    let a := (compactFormsInclusionValue S).f (q : ℤ) x
    let c := (ordinaryIntegrationValue S).f (q : ℤ) a
    obtain ⟨ha, hα⟩ := hrep S laws h K q x hK
    have hz := integrated_restriction_zero S K (hsquare S _) (q : ℤ) a ha
    obtain ⟨r, hr⟩ := smooth_kernel_representative S K (q : ℤ) c hz
    have hx : (compactIntegrationValue S hi).f (q : ℤ) x = (smoothIntoUnion S K).f (q : ℤ) r :=
      Subtype.ext hr.symm
    have hform : relativeFormsConeStageMap S laws K ≫ aMap =
        η.app K ≫ colimit.ι G K := by
      change (relativeFormsConeCocone S laws).ι.app K ≫ e.hom ≫ colimMap η = _
      rw [hc.comp_coconePointUniqueUpToIso_hom_assoc (colimit.isColimit F)]
      exact ι_colimMap η K
    have hsmooth : smoothIntoUnion S K ≫ bMap = κ.app K ≫ colimit.ι G K := by
      have hι : colimit.ι (smoothDiagram S) K ≫ smoothUnionComparison S = smoothIntoUnion S K :=
        colimit.ι_desc (smoothUnionCocone S) K
      rw [← hι, Category.assoc]
      change colimit.ι (smoothDiagram S) K ≫
        smoothUnionComparison S ≫ inv (smoothUnionComparison S) ≫ colimMap κ = _
      rw [IsIso.hom_inv_id_assoc, ι_colimMap]
    have hη : (η.app K).f (q : ℤ) (a, 0) = (c, 0) := by
      change (c, (ordinaryIntegrationValue (openManifold S (compactComplementValue S K))).f
        ((q : ℤ) + (-1)) 0) = (c, 0)
      rw [map_zero]
    have hκ : (κ.app K).f (q : ℤ) r = (c, 0) := by
      change ((smoothInclusion S K).f (q : ℤ) r, 0) = (c, 0)
      rw [hr]
    have hformq := congrArg (fun m => m.f (q : ℤ) (a, 0)) hform
    have hsmoothq := congrArg (fun m => m.f (q : ℤ) r) hsmooth
    change aMap.f (q : ℤ) ((relativeFormsConeStageMap S laws K).f (q : ℤ) (a, 0)) =
      (colimit.ι G K).f (q : ℤ) ((η.app K).f (q : ℤ) (a, 0)) at hformq
    change (relativeFormsConeStageMap S laws K).f (q : ℤ) (a, 0) =
      (compactFormsToConeValue S h).f (q : ℤ) x at hα
    change bMap.f (q : ℤ) ((smoothIntoUnion S K).f (q : ℤ) r) =
      (colimit.ι G K).f (q : ℤ) ((κ.app K).f (q : ℤ) r) at hsmoothq
    rw [hα, hη] at hformq
    rw [hκ] at hsmoothq
    change aMap.f (q : ℤ) ((compactFormsToConeValue S h).f (q : ℤ) x) =
      bMap.f (q : ℤ) ((compactIntegrationValue S hi).f (q : ℤ) x)
    rw [hx]
    exact hformq.trans hsmoothq.symm

theorem compactIntegration_quasiIso_conditional
    (hsquare : RelativeIntegrationSquare.{u}) (hnested : RelativeComparisonsNested.{u})
    (hI : RelativeIntegrationQuasiIso.{u}) (hrep : CompactFormsToConeRepresentative.{u})
    (hcone : RelativeFormsConeColimit.{u}) (hquasi : CompactFormsToConeQuasiIso.{u}) :
    CompactIntegrationQuasiIso.{u} := by
  intro n M _ S
  letI := S.topologicalManifold.hausdorff
  letI := (CompactCochains.smooth_union_identification S).1
  let hi := compactIntegration_support_conditional hsquare hrep hcone hquasi S
  refine ⟨hi, ?_⟩
  obtain ⟨laws, ⟨hc⟩⟩ := hcone S
  obtain ⟨h, hh⟩ := hquasi S
  let e := hc.coconePointUniqueUpToIso (colimit.isColimit (relativeFormsConeDiagram S laws))
  let η := relativeIntegrationOnSupports S laws hsquare hnested
  let κ := smoothKernelToConeOnSupports S hnested
  have hη : QuasiIso (colimMap η) :=
    FilteredCohomology.colimitQuasiIso η (fun K => hI S K (hsquare S _))
  have hκ : QuasiIso (colimMap κ) :=
    FilteredCohomology.colimitQuasiIso κ (fun K => quasiIso_kernelToRelativeCone _
      (fun q => (restriction_surjective S (compactComplementValue S K) q).2))
  apply (quasiIso_iff_comp_right _ (inv (smoothUnionComparison S) ≫ colimMap κ)).mp
  rw [← integration_limit_triangle S laws hc hsquare hnested hrep h hi]
  exact inferInstanceAs (QuasiIso (compactFormsToConeValue S h ≫ (e.hom ≫ colimMap η)))

theorem compactDeRhamComparison_conditional
    (hsquare : RelativeIntegrationSquare.{u}) (hnested : RelativeComparisonsNested.{u})
    (hI : RelativeIntegrationQuasiIso.{u}) (hρ : RelativeComparisonQuasiIso.{u})
    (hrep : CompactFormsToConeRepresentative.{u}) (hcone : RelativeFormsConeColimit.{u})
    (hquasi : CompactFormsToConeQuasiIso.{u}) : CompactDeRhamComparison.{u} := by
  intro n M _ S
  obtain ⟨hi, hIq⟩ :=
    compactIntegration_quasiIso_conditional hsquare hnested hI hrep hcone hquasi S
  obtain ⟨hρ', hρq⟩ := compactRestriction_quasiIso_conditional hnested hρ S
  exact ⟨hi, hρ', hIq, hρq, fun q => ⟨compactDeRhamEquivValue S hi hρ' q hIq hρq, rfl⟩⟩

end Top03.DeRham

universe v8_closure_172bb779ac4a5807_u0
theorem _root_.«Top03».«DeRham».«compactDeRhamComparison» : _root_.«Specs».«Top03».«DeRham».«CompactDeRhamComparison».{v8_closure_172bb779ac4a5807_u0} :=
  @_root_.«Top03».«DeRham».«compactDeRhamComparison_conditional».{v8_closure_172bb779ac4a5807_u0} (@_root_.«Top03».«DeRham».«relativeIntegration_square».{v8_closure_172bb779ac4a5807_u0}) (@_root_.«Top03».«DeRham».«relativeComparisons_nested».{v8_closure_172bb779ac4a5807_u0}) (@_root_.«Top03».«DeRham».«relativeIntegration_quasiIso».{v8_closure_172bb779ac4a5807_u0}) (@_root_.«Top03».«DeRham».«relativeComparison_quasiIso».{v8_closure_172bb779ac4a5807_u0}) (@_root_.«Top03».«DeRham».«compactFormsToConeRepresentative».{v8_closure_172bb779ac4a5807_u0}) (@_root_.«Top03».«DeRham».«relativeFormsConeColimit».{v8_closure_172bb779ac4a5807_u0}) (@_root_.«Top03».«DeRham».«compactFormsToConeQuasiIso».{v8_closure_172bb779ac4a5807_u0})
def _root_.«Top03».«DeRham».«compactDeRhamEquiv» : _root_.«Specs».«Top03».«DeRham».«CompactDeRhamEquivType».{v8_closure_172bb779ac4a5807_u0} :=
  @_root_.«Top03».«DeRham».«compactDeRhamEquiv_conditional».{v8_closure_172bb779ac4a5807_u0}
def _root_.«Top03».«DeRham».«compactIntegration» : _root_.«Specs».«Top03».«DeRham».«CompactIntegrationType».{v8_closure_172bb779ac4a5807_u0} :=
  @_root_.«Top03».«DeRham».«compactIntegration_conditional».{v8_closure_172bb779ac4a5807_u0}
theorem _root_.«Top03».«DeRham».«compactIntegration_atSupport» : _root_.«Specs».«Top03».«DeRham».«CompactIntegrationAtSupport».{v8_closure_172bb779ac4a5807_u0} :=
  @_root_.«Top03».«DeRham».«compactIntegration_atSupport_conditional».{v8_closure_172bb779ac4a5807_u0} (@_root_.«Top03».«DeRham».«relativeIntegration_square».{v8_closure_172bb779ac4a5807_u0}) (@_root_.«Top03».«DeRham».«compactFormsToConeRepresentative».{v8_closure_172bb779ac4a5807_u0}) (@_root_.«Top03».«DeRham».«relativeFormsConeColimit».{v8_closure_172bb779ac4a5807_u0}) (@_root_.«Top03».«DeRham».«compactFormsToConeQuasiIso».{v8_closure_172bb779ac4a5807_u0})
theorem _root_.«Top03».«DeRham».«compactIntegration_evaluation» : _root_.«Specs».«Top03».«DeRham».«CompactIntegrationEvaluation».{v8_closure_172bb779ac4a5807_u0} :=
  @_root_.«Top03».«DeRham».«compactIntegration_evaluation_conditional».{v8_closure_172bb779ac4a5807_u0}
theorem _root_.«Top03».«DeRham».«compactIntegration_quasiIso» : _root_.«Specs».«Top03».«DeRham».«CompactIntegrationQuasiIso».{v8_closure_172bb779ac4a5807_u0} :=
  @_root_.«Top03».«DeRham».«compactIntegration_quasiIso_conditional».{v8_closure_172bb779ac4a5807_u0} (@_root_.«Top03».«DeRham».«relativeIntegration_square».{v8_closure_172bb779ac4a5807_u0}) (@_root_.«Top03».«DeRham».«relativeComparisons_nested».{v8_closure_172bb779ac4a5807_u0}) (@_root_.«Top03».«DeRham».«relativeIntegration_quasiIso».{v8_closure_172bb779ac4a5807_u0}) (@_root_.«Top03».«DeRham».«compactFormsToConeRepresentative».{v8_closure_172bb779ac4a5807_u0}) (@_root_.«Top03».«DeRham».«relativeFormsConeColimit».{v8_closure_172bb779ac4a5807_u0}) (@_root_.«Top03».«DeRham».«compactFormsToConeQuasiIso».{v8_closure_172bb779ac4a5807_u0})
theorem _root_.«Top03».«DeRham».«compactIntegration_support» : _root_.«Specs».«Top03».«DeRham».«CompactIntegrationSupport».{v8_closure_172bb779ac4a5807_u0} :=
  @_root_.«Top03».«DeRham».«compactIntegration_support_conditional».{v8_closure_172bb779ac4a5807_u0} (@_root_.«Top03».«DeRham».«relativeIntegration_square».{v8_closure_172bb779ac4a5807_u0}) (@_root_.«Top03».«DeRham».«compactFormsToConeRepresentative».{v8_closure_172bb779ac4a5807_u0}) (@_root_.«Top03».«DeRham».«relativeFormsConeColimit».{v8_closure_172bb779ac4a5807_u0}) (@_root_.«Top03».«DeRham».«compactFormsToConeQuasiIso».{v8_closure_172bb779ac4a5807_u0})
def _root_.«Top03».«DeRham».«compactRestriction» : _root_.«Specs».«Top03».«DeRham».«CompactRestrictionType».{v8_closure_172bb779ac4a5807_u0} :=
  @_root_.«Top03».«DeRham».«compactRestriction_conditional».{v8_closure_172bb779ac4a5807_u0}
theorem _root_.«Top03».«DeRham».«compactRestriction_evaluation» : _root_.«Specs».«Top03».«DeRham».«CompactRestrictionEvaluation».{v8_closure_172bb779ac4a5807_u0} :=
  @_root_.«Top03».«DeRham».«compactRestriction_evaluation_conditional».{v8_closure_172bb779ac4a5807_u0}
theorem _root_.«Top03».«DeRham».«compactRestriction_onStage» : _root_.«Specs».«Top03».«DeRham».«CompactRestrictionOnStage».{v8_closure_172bb779ac4a5807_u0} :=
  @_root_.«Top03».«DeRham».«compactRestriction_onStage_conditional».{v8_closure_172bb779ac4a5807_u0}
theorem _root_.«Top03».«DeRham».«compactRestriction_quasiIso» : _root_.«Specs».«Top03».«DeRham».«CompactRestrictionQuasiIso».{v8_closure_172bb779ac4a5807_u0} :=
  @_root_.«Top03».«DeRham».«compactRestriction_quasiIso_conditional».{v8_closure_172bb779ac4a5807_u0} (@_root_.«Top03».«DeRham».«relativeComparisons_nested».{v8_closure_172bb779ac4a5807_u0}) (@_root_.«Top03».«DeRham».«relativeComparison_quasiIso».{v8_closure_172bb779ac4a5807_u0})
theorem _root_.«Top03».«DeRham».«compactRestriction_support» : _root_.«Specs».«Top03».«DeRham».«CompactRestrictionSupport».{v8_closure_172bb779ac4a5807_u0} :=
  @_root_.«Top03».«DeRham».«compactRestriction_support_conditional».{v8_closure_172bb779ac4a5807_u0}
