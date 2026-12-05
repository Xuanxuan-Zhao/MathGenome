import MathGenome.Internal.AlgebraicTopologyDeepening.Specs.Top03.DeRham.CompactCochains
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Cohomology.Pairs

import MathGenome.Internal.AlgebraicTopologyDeepening.Top03.DeRham.RelativeCochains
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open Top03Specs.DeRham.RelativeCochains
open P202Specs.SmoothSingularComparison

namespace Top03.DeRham.CompactCochains

universe u

open Top03Specs.DeRham.CompactCochains

noncomputable def ordinaryDiagram_conditional : ordinaryDiagram_type.{u} := ordinaryDiagram
noncomputable def smoothDiagram_conditional : smoothDiagram_type.{u} := @smoothDiagram
noncomputable def ordinaryCompactCochains_conditional : ordinaryComplex_type.{u} :=
  ordinaryCompactCochains
noncomputable def smoothCompactCochains_conditional : smoothComplex_type.{u} :=
  @smoothCompactCochains
noncomputable def ordinaryUnion_conditional : ordinaryComplex_type.{u} := ordinaryUnion
noncomputable def smoothUnion_conditional : smoothComplex_type.{u} := @smoothUnion
noncomputable def ordinaryUnionComparison_conditional : ordinaryUnionComparison_type.{u} :=
  ordinaryUnionComparison
noncomputable def smoothUnionComparison_conditional : smoothUnionComparison_type.{u} :=
  @smoothUnionComparison
abbrev compactCohomology_conditional : compactCohomology_type.{u} :=
  P202Specs.CompactSupport.CompactCohomology ℝ

/-- A cocone of degreewise embeddings covering its point realizes the directed colimit. -/
private theorem isIso_desc_of_stage_embeddings {J : Type u} [SemilatticeSup J] [Nonempty J]
    (F : J ⥤ RealCochainComplex.{u}) (s : Cocone F)
    (hinj : ∀ j q, Function.Injective ((s.ι.app j).f q))
    (hcover : ∀ q (x : s.pt.X q), ∃ j y, (s.ι.app j).f q y = x) :
    IsIso (colimit.desc F s) := by
  have componentIso (q : ℤ) : IsIso ((colimit.desc F s).f q) := by
    let E := HomologicalComplex.eval (ModuleCat.{u} ℝ) (ComplexShape.up ℤ) q
    let T := F ⋙ E
    have hcol : IsColimit (E.mapCocone (colimit.cocone F)) :=
      isColimitOfPreserves (HomologicalComplex.eval _ _ q) (colimit.isColimit F)
    let hmodule := ModuleCat.FilteredColimits.colimitCoconeIsColimit T
    let e := hmodule.coconePointUniqueUpToIso hcol
    have hrepr (x : (colimit F).X q) : ∃ j y, (colimit.ι F j).f q y = x := by
      obtain ⟨j, y, hy⟩ := ModuleCat.FilteredColimits.M.mk_surjective T (e.inv x)
      refine ⟨j, y, ?_⟩
      have h : e.hom (ModuleCat.FilteredColimits.M.mk T ⟨j, y⟩) = (colimit.ι F j).f q y :=
        congrArg (fun f : T.obj j ⟶ (colimit F).X q => f y)
          (hmodule.fac (E.mapCocone (colimit.cocone F)) j)
      rw [← h, hy]
      exact e.toLinearEquiv.apply_symm_apply x
    have hfac (j : J) (x : (F.obj j).X q) :
        (colimit.desc F s).f q ((colimit.ι F j).f q x) = (s.ι.app j).f q x :=
      congrArg (fun f : F.obj j ⟶ s.pt => f.f q x) (colimit.ι_desc s j)
    have hmove {j k : J} (f : j ⟶ k) (x : (F.obj j).X q) :
        (colimit.ι F k).f q ((F.map f).f q x) = (colimit.ι F j).f q x :=
      congrArg (fun g : F.obj j ⟶ colimit F => g.f q x) (colimit.w F f)
    have hleg {j k : J} (f : j ⟶ k) (x : (F.obj j).X q) :
        (s.ι.app k).f q ((F.map f).f q x) = (s.ι.app j).f q x :=
      congrArg (fun g : F.obj j ⟶ s.pt => g.f q x) (s.w f)
    apply (ConcreteCategory.isIso_iff_bijective _).mpr
    constructor
    · intro x y he
      obtain ⟨j, xj, rfl⟩ := hrepr x
      obtain ⟨k, yk, rfl⟩ := hrepr y
      let fj : j ⟶ j ⊔ k := homOfLE le_sup_left
      let fk : k ⟶ j ⊔ k := homOfLE le_sup_right
      rw [hfac, hfac] at he
      have hstage : (F.map fj).f q xj = (F.map fk).f q yk :=
        hinj (j ⊔ k) q ((hleg fj xj).trans (he.trans (hleg fk yk).symm))
      rw [← hmove fj xj, ← hmove fk yk, hstage]
    · intro x
      obtain ⟨j, y, rfl⟩ := hcover q x
      exact ⟨(colimit.ι F j).f q y, hfac j y⟩
  exact HomologicalComplex.Hom.isIso_of_components _

theorem ordinary_union_identification_conditional : ordinaryUnionIdentification_type.{u} := by
  intro M _
  refine ⟨isIso_desc_of_stage_embeddings (ordinaryDiagram M) (ordinaryUnionCocone M) ?_ ?_, ?_⟩
  · intro K q x y he
    have h := P202.CohomologyPairs.short_exact ℝ ℝ
      (P202Specs.LocalOrientation.supportedPair M K) q
    exact h.moduleCat_injective_f (congrArg Subtype.val he)
  · intro q c
    obtain ⟨K, r, hr⟩ := c.property
    exact ⟨K, r, Subtype.ext hr⟩
  · intro K q r
    change (((colimit.ι (ordinaryDiagram M) K ≫
      colimit.desc (ordinaryDiagram M) (ordinaryUnionCocone M)).f q) r).val = _
    rw [colimit.ι_desc]
    rfl

theorem smooth_union_identification_conditional : smoothUnionIdentification_type.{u} := by
  intro n a M _ _ S
  refine ⟨isIso_desc_of_stage_embeddings (smoothDiagram S) (smoothUnionCocone S) ?_ ?_, ?_⟩
  · intro K q x y he
    exact (ModuleCat.mono_iff_injective ((smoothInclusion S K).f q)).mp inferInstance
      (congrArg Subtype.val he)
  · intro q c
    obtain ⟨K, r, hr⟩ := (smoothMemUnion S q c.val).mp c.property
    exact ⟨K, r, Subtype.ext hr⟩
  · intro K q r
    change (((colimit.ι (smoothDiagram S) K ≫
      colimit.desc (smoothDiagram S) (smoothUnionCocone S)).f q) r).val = _
    rw [colimit.ι_desc]
    rfl

private theorem image_iff_restriction_zero (row : ShortComplex RealCochainComplex.{u})
    (q : ℤ) (hrow : (row.map (HomologicalComplex.eval _ _ q)).Exact) (c : row.X₂.X q) :
    (∃ r, row.f.f q r = c) ↔ row.g.f q c = 0 := by
  constructor
  · rintro ⟨r, rfl⟩
    exact (row.map (HomologicalComplex.eval _ _ q)).moduleCat_zero_apply r
  · exact (ShortComplex.moduleCat_exact_iff _).mp hrow c

theorem ordinary_union_kernel_conditional : ordinaryUnionKernel_type.{u} := by
  intro M _ _ q c
  change (∃ (K : Supports M), ∃ r, (ordinaryRow (complement K)).f.f q r = c) ↔ _
  apply exists_congr
  intro K
  exact image_iff_restriction_zero (ordinaryRow (complement K)) q
    ((P202.CohomologyPairs.short_exact ℝ ℝ (openPair (complement K)) q).exact) c

theorem smooth_union_kernel_conditional : smoothUnionKernel_type.{u} := by
  intro n a M _ _ S q c
  rw [smoothMemUnion]
  apply exists_congr
  intro K
  exact image_iff_restriction_zero (smoothRow S (complement K)) q
    ((ShortComplex.kernelSequence_exact (smoothOpenRestriction S (complement K))).map
      (HomologicalComplex.eval _ _ q)) c

theorem ordinary_union_vanishing_conditional (vanishing : ordinaryVanishing_type.{u}) :
    ordinaryUnionVanishing_type.{u} := by
  intro M _ _ q c
  change (∃ (K : Supports M), ∃ r, (ordinaryRow (complement K)).f.f (q : ℤ) r = c) ↔ _
  exact exists_congr (fun K => vanishing (complement K) q c)

theorem smooth_union_vanishing_conditional (vanishing : smoothVanishing_type.{u}) :
    smoothUnionVanishing_type.{u} := by
  intro n a M _ _ S q c
  rw [smoothMemUnion]
  exact exists_congr (fun K => vanishing S (complement K) q c)

theorem ordinary_union_differential_conditional : ordinaryUnionDifferential_type.{u} :=
  by intro M _ p q c; rfl

theorem smooth_union_differential_conditional : smoothUnionDifferential_type.{u} :=
  by intro n a M _ _ S p q c; rfl

end Top03.DeRham.CompactCochains

universe v8_closure_8f450dfbc34c6741_u0
abbrev _root_.«Top03».«DeRham».«CompactCochains».«compactCohomology» : _root_.«Top03Specs».«DeRham».«CompactCochains».«compactCohomology_type».{v8_closure_8f450dfbc34c6741_u0} :=
  @_root_.«Top03».«DeRham».«CompactCochains».«compactCohomology_conditional».{v8_closure_8f450dfbc34c6741_u0}
noncomputable def _root_.«Top03».«DeRham».«CompactCochains».«ordinaryCompactCochains» : _root_.«Top03Specs».«DeRham».«CompactCochains».«ordinaryComplex_type».{v8_closure_8f450dfbc34c6741_u0} :=
  @_root_.«Top03».«DeRham».«CompactCochains».«ordinaryCompactCochains_conditional».{v8_closure_8f450dfbc34c6741_u0}
noncomputable def _root_.«Top03».«DeRham».«CompactCochains».«ordinaryDiagram» : _root_.«Top03Specs».«DeRham».«CompactCochains».«ordinaryDiagram_type».{v8_closure_8f450dfbc34c6741_u0} :=
  @_root_.«Top03».«DeRham».«CompactCochains».«ordinaryDiagram_conditional».{v8_closure_8f450dfbc34c6741_u0}
noncomputable def _root_.«Top03».«DeRham».«CompactCochains».«ordinaryUnion» : _root_.«Top03Specs».«DeRham».«CompactCochains».«ordinaryComplex_type».{v8_closure_8f450dfbc34c6741_u0} :=
  @_root_.«Top03».«DeRham».«CompactCochains».«ordinaryUnion_conditional».{v8_closure_8f450dfbc34c6741_u0}
noncomputable def _root_.«Top03».«DeRham».«CompactCochains».«ordinaryUnionComparison» : _root_.«Top03Specs».«DeRham».«CompactCochains».«ordinaryUnionComparison_type».{v8_closure_8f450dfbc34c6741_u0} :=
  @_root_.«Top03».«DeRham».«CompactCochains».«ordinaryUnionComparison_conditional».{v8_closure_8f450dfbc34c6741_u0}
theorem _root_.«Top03».«DeRham».«CompactCochains».«ordinary_union_differential» : _root_.«Top03Specs».«DeRham».«CompactCochains».«ordinaryUnionDifferential_type».{v8_closure_8f450dfbc34c6741_u0} :=
  @_root_.«Top03».«DeRham».«CompactCochains».«ordinary_union_differential_conditional».{v8_closure_8f450dfbc34c6741_u0}
theorem _root_.«Top03».«DeRham».«CompactCochains».«ordinary_union_identification» : _root_.«Top03Specs».«DeRham».«CompactCochains».«ordinaryUnionIdentification_type».{v8_closure_8f450dfbc34c6741_u0} :=
  @_root_.«Top03».«DeRham».«CompactCochains».«ordinary_union_identification_conditional».{v8_closure_8f450dfbc34c6741_u0}
theorem _root_.«Top03».«DeRham».«CompactCochains».«ordinary_union_kernel» : _root_.«Top03Specs».«DeRham».«CompactCochains».«ordinaryUnionKernel_type».{v8_closure_8f450dfbc34c6741_u0} :=
  @_root_.«Top03».«DeRham».«CompactCochains».«ordinary_union_kernel_conditional».{v8_closure_8f450dfbc34c6741_u0}
theorem _root_.«Top03».«DeRham».«CompactCochains».«ordinary_union_vanishing» : _root_.«Top03Specs».«DeRham».«CompactCochains».«ordinaryUnionVanishing_type».{v8_closure_8f450dfbc34c6741_u0} :=
  @_root_.«Top03».«DeRham».«CompactCochains».«ordinary_union_vanishing_conditional».{v8_closure_8f450dfbc34c6741_u0} (@_root_.«Top03».«DeRham».«ordinary_vanishing».{v8_closure_8f450dfbc34c6741_u0})
noncomputable def _root_.«Top03».«DeRham».«CompactCochains».«smoothCompactCochains» : _root_.«Top03Specs».«DeRham».«CompactCochains».«smoothComplex_type».{v8_closure_8f450dfbc34c6741_u0} :=
  @_root_.«Top03».«DeRham».«CompactCochains».«smoothCompactCochains_conditional».{v8_closure_8f450dfbc34c6741_u0}
noncomputable def _root_.«Top03».«DeRham».«CompactCochains».«smoothDiagram» : _root_.«Top03Specs».«DeRham».«CompactCochains».«smoothDiagram_type».{v8_closure_8f450dfbc34c6741_u0} :=
  @_root_.«Top03».«DeRham».«CompactCochains».«smoothDiagram_conditional».{v8_closure_8f450dfbc34c6741_u0}
noncomputable def _root_.«Top03».«DeRham».«CompactCochains».«smoothUnion» : _root_.«Top03Specs».«DeRham».«CompactCochains».«smoothComplex_type».{v8_closure_8f450dfbc34c6741_u0} :=
  @_root_.«Top03».«DeRham».«CompactCochains».«smoothUnion_conditional».{v8_closure_8f450dfbc34c6741_u0}
noncomputable def _root_.«Top03».«DeRham».«CompactCochains».«smoothUnionComparison» : _root_.«Top03Specs».«DeRham».«CompactCochains».«smoothUnionComparison_type».{v8_closure_8f450dfbc34c6741_u0} :=
  @_root_.«Top03».«DeRham».«CompactCochains».«smoothUnionComparison_conditional».{v8_closure_8f450dfbc34c6741_u0}
theorem _root_.«Top03».«DeRham».«CompactCochains».«smooth_union_differential» : _root_.«Top03Specs».«DeRham».«CompactCochains».«smoothUnionDifferential_type».{v8_closure_8f450dfbc34c6741_u0} :=
  @_root_.«Top03».«DeRham».«CompactCochains».«smooth_union_differential_conditional».{v8_closure_8f450dfbc34c6741_u0}
theorem _root_.«Top03».«DeRham».«CompactCochains».«smooth_union_identification» : _root_.«Top03Specs».«DeRham».«CompactCochains».«smoothUnionIdentification_type».{v8_closure_8f450dfbc34c6741_u0} :=
  @_root_.«Top03».«DeRham».«CompactCochains».«smooth_union_identification_conditional».{v8_closure_8f450dfbc34c6741_u0}
theorem _root_.«Top03».«DeRham».«CompactCochains».«smooth_union_kernel» : _root_.«Top03Specs».«DeRham».«CompactCochains».«smoothUnionKernel_type».{v8_closure_8f450dfbc34c6741_u0} :=
  @_root_.«Top03».«DeRham».«CompactCochains».«smooth_union_kernel_conditional».{v8_closure_8f450dfbc34c6741_u0}
theorem _root_.«Top03».«DeRham».«CompactCochains».«smooth_union_vanishing» : _root_.«Top03Specs».«DeRham».«CompactCochains».«smoothUnionVanishing_type».{v8_closure_8f450dfbc34c6741_u0} :=
  @_root_.«Top03».«DeRham».«CompactCochains».«smooth_union_vanishing_conditional».{v8_closure_8f450dfbc34c6741_u0} (@_root_.«Top03».«DeRham».«smooth_vanishing».{v8_closure_8f450dfbc34c6741_u0})
