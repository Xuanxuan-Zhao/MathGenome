import MathGenome.Internal.AlgebraicTopologyDeepening.Specs.Top03.DeRham.OrdinaryIntegration

import MathGenome.Internal.AlgebraicTopologyDeepening.Top03.DeRham.Forms
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite
open scoped Simplicial
open SmoothManifolds SmoothManifolds.MayerVietorisData
open P202Specs.DeRhamComparison P202Specs.SmoothSingularComparison
open P202.DeRhamComparison (integrationInDegree integrationInDegree_evaluation
  smoothCochain_ext integrationToCycles integrationToCycles_i smoothIntegrationCohomology
  smoothIntegrationCohomology_class)
open Specs.Top03.DeRham

universe u

namespace Top03.DeRham

variable {n m : ℕ} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]

noncomputable def ordinaryIntegration_conditional :
    OrdinaryIntegrationType.{u} := ordinaryIntegrationValue

private theorem integration_apply (S : Manifold n M) (q : ℕ)
    (x : (formsValue S).X (q : ℤ)) :
    (ordinaryIntegrationValue S).f (q : ℤ) x =
      integrationInDegree S (intrinsicIntegration S) q ((formsDegree S q).hom x) := rfl

theorem ordinaryIntegration_evaluation_conditional : OrdinaryIntegrationEvaluation.{u} := by
  intro n M _ S q ω σ
  rw [integration_apply, Iso.inv_hom_id_apply, integrationInDegree_evaluation]

private theorem smoothCochains_zero_of_chain_zero (S : Manifold n M) (j : ℤ)
    (h : IsZero ((smoothOrdinaryComplex S).X j)) :
    IsZero ((smoothCochains S).X j) := by
  let := ModuleCat.subsingleton_of_isZero h
  apply ModuleCat.isZero_iff_subsingleton.mpr
  constructor
  intro c d
  change (show (smoothOrdinaryComplex S).X j →ₗ[ℝ] ℝ from c) = d
  ext x
  rw [Subsingleton.elim x (0 : (smoothOrdinaryComplex S).X j), map_zero, map_zero]

theorem smoothCochains_negative_conditional : SmoothCochainsNegative.{u} := by
  intro n M _ S j hj
  apply smoothCochains_zero_of_chain_zero
  exact (smoothComplex S).isZero_extend_X (P202Specs.SingularChains.degreeEmbedding 0) j
    (by intro q; change (0 : ℤ) + q ≠ j; omega)

theorem smoothCochains_empty_conditional : SmoothCochainsEmpty.{u} := by
  intro n M _ _ S j
  cases j with
  | negSucc k => exact smoothCochains_negative_conditional S _ (Int.negSucc_lt_zero k)
  | ofNat q =>
    apply ModuleCat.isZero_iff_subsingleton.mpr
    constructor
    intro c d
    apply smoothCochain_ext S c d
    intro σ
    exact isEmptyElim ((p104Simplex S σ).val
      (SmoothSingularData.vertex (0 : Fin (q + 1))))

private def formCohomologyEquiv (hneg : FormsNegative.{u}) (hd : ExtendCochainDifferential.{u})
    (S : Manifold n M) (q : ℕ) :
    (globalComplex (calculus S)).H q ≃ₗ[ℝ] (formsValue S).homology (q : ℤ) :=
  P202.DeRhamComparison.CategoricalBridge.cohomologyEquiv
    (globalComplex (calculus S)) (formsValue S)
    (fun k => (formsDegree S k).symm.toLinearEquiv)
    (by
      intro k x
      have hk := hd (globalComplex (calculus S)) k
      change (formsValue S).d (k : ℤ) ((k + 1 : ℕ) : ℤ) ≫ (formsDegree S (k + 1)).hom =
        (formsDegree S k).hom ≫ ModuleCat.ofHom ((globalComplex (calculus S)).d k) at hk
      apply (formsDegree S (k + 1)).toLinearEquiv.injective
      have h := congrArg (fun g => g ((formsDegree S k).inv x)) hk
      change (formsDegree S (k + 1)).hom
          ((formsValue S).d (k : ℤ) ((k + 1 : ℕ) : ℤ) ((formsDegree S k).inv x)) =
        (globalComplex (calculus S)).d k ((formsDegree S k).hom ((formsDegree S k).inv x)) at h
      change (formsDegree S (k + 1)).hom
          ((formsValue S).d (k : ℤ) ((k + 1 : ℕ) : ℤ) ((formsDegree S k).inv x)) =
        (formsDegree S (k + 1)).hom
          ((formsDegree S (k + 1)).inv ((globalComplex (calculus S)).d k x))
      rw [Iso.inv_hom_id_apply] at h ⊢
      exact h)
    ((hneg S (-1) (by decide)).1.eq_of_src _ _) q

/-- Compare on a closed representative before passing to the cohomology quotient. -/
private theorem integration_homologyMap_eq (hneg : FormsNegative.{u})
    (hd : ExtendCochainDifferential.{u}) (S : Manifold n M) (q : ℕ)
    (x : (globalComplex (calculus S)).H q) :
    homologyMap (ordinaryIntegrationValue S) (q : ℤ) (formCohomologyEquiv hneg hd S q x) =
      smoothIntegrationCohomology S (intrinsicIntegration S) q x := by
  obtain ⟨ω, rfl⟩ := (globalComplex (calculus S)).class_surjective q x
  rw [formCohomologyEquiv, P202.DeRhamComparison.CategoricalBridge.cohomologyEquiv_class,
    P202.UniversalCoefficientsCohomology.cycleClass_map,
    P202.UniversalCoefficientsCohomology.cycleClass_eq]
  refine Eq.trans ?_ (smoothIntegrationCohomology_class S (intrinsicIntegration S) q ω).symm
  apply congrArg ((smoothCochains S).homologyπ (q : ℤ))
  apply (ModuleCat.mono_iff_injective ((smoothCochains S).iCycles (q : ℤ))).mp inferInstance
  refine Eq.trans ?_ (integrationToCycles_i S (intrinsicIntegration S) q ω).symm
  let C := smoothCochains S
  let H := ordinaryIntegrationValue S
  have underlying (z : P202Specs.UniversalCoefficients.Algebraic.cycles C (q : ℤ)) :
      C.iCycles (q : ℤ) ((C.sc (q : ℤ)).moduleCatCyclesIso.inv z) = z.val :=
    congrArg (fun g => g z) (C.sc (q : ℤ)).moduleCatCyclesIso_inv_iCycles
  refine (underlying _).trans ?_
  change H.f (q : ℤ) ((formsDegree S q).inv ω.val) =
    integrationInDegree S (intrinsicIntegration S) q ω.val
  rw [integration_apply, Iso.inv_hom_id_apply]

theorem ordinaryIntegration_quasiIso_conditional
    (hneg : FormsNegative.{u}) (hd : ExtendCochainDifferential.{u}) :
    OrdinaryIntegrationQuasiIso.{u} := by
  intro n M _ S
  rw [quasiIso_iff]
  intro j
  apply (quasiIsoAt_iff_isIso_homologyMap _ _).mpr
  cases j with
  | negSucc k =>
    have hs := (hneg S (Int.negSucc k) (Int.negSucc_lt_zero k)).1
    have ht := smoothCochains_negative_conditional S _ (Int.negSucc_lt_zero k)
    exact (ShortComplex.isZero_homology_of_isZero_X₂ _ hs).isIso
      (ShortComplex.isZero_homology_of_isZero_X₂ _ ht) _
  | ofNat q =>
    apply (ConcreteCategory.isIso_iff_bijective _).mpr
    obtain ⟨e, he⟩ := P202.DeRhamComparison.deRhamComparison.{u}.1 S
      (cotangent S) (formBundle S) (calculus S)
    have hbij := P202.DeRhamComparison.smoothIntegrationCohomology_bijective_of_comparison
      S (intrinsicIntegration S) e he q
    have hcomp : (fun y => homologyMap (ordinaryIntegrationValue S) (q : ℤ) y) =
        (smoothIntegrationCohomology S (intrinsicIntegration S) q) ∘
          (formCohomologyEquiv hneg hd S q).symm := by
      funext y
      obtain ⟨x, rfl⟩ := (formCohomologyEquiv hneg hd S q).surjective y
      rw [Function.comp_apply, LinearEquiv.symm_apply_apply, integration_homologyMap_eq]
    change Function.Bijective (fun y => homologyMap (ordinaryIntegrationValue S) (q : ℤ) y)
    rw [hcomp]
    exact hbij.comp (formCohomologyEquiv hneg hd S q).symm.bijective

private def postcomposeSimplex (S : Manifold n M) (T : Manifold m N)
    (f : M → N) (hf : MapData.IsSmoothMap S T f) {q : ℕ} (σ : SmoothSimplex S q) :
    SmoothSimplex T q :=
  ⟨(TopCat.toSSet.map (underlyingMap S T f hf)).app (op ⦋q⦌) σ.val,
    isSmoothSimplex_map S T f hf q σ.property⟩

private theorem evaluate_smoothPullback (S : Manifold n M) (T : Manifold m N)
    (f : M → N) (hf : MapData.IsSmoothMap S T f) {q : ℕ}
    (c : (smoothCochains T).X (q : ℤ)) (σ : SmoothSimplex S q) :
    evaluateSmoothCochain S ((smoothCochainMap S T f hf).f (q : ℤ) c) σ =
      evaluateSmoothCochain T c (postcomposeSimplex S T f hf σ) := by
  have hgen : (smoothChainMap S T f hf).f q (smoothGenerator S σ) =
      smoothGenerator T (postcomposeSimplex S T f hf σ) := by
    apply Subtype.ext
    exact P202.SingularChains.chainMap_single ℝ ℝ (underlyingMap S T f hf) q σ.val 1
  have hdegree : (smoothOrdinaryMap S T f hf).f (q : ℤ) =
      (smoothDegreeIso S q).hom ≫ (smoothChainMap S T f hf).f q ≫
        (smoothDegreeIso T q).inv := by
    exact HomologicalComplex.extendMap_f (smoothChainMap S T f hf)
      (P202Specs.SingularChains.degreeEmbedding 0) (i := q) (i' := (q : ℤ)) (by
        change (0 : ℤ) + q = q
        simp)
  let φ : (smoothOrdinaryComplex T).X (q : ℤ) →ₗ[ℝ] ℝ := c
  change φ ((smoothOrdinaryMap S T f hf).f (q : ℤ)
      ((smoothDegreeIso S q).inv (smoothGenerator S σ))) =
    φ ((smoothDegreeIso T q).inv (smoothGenerator T (postcomposeSimplex S T f hf σ)))
  rw [hdegree, ModuleCat.comp_apply, Iso.inv_hom_id_apply, ModuleCat.comp_apply]
  exact congrArg (fun z => φ ((smoothDegreeIso T q).inv z)) hgen

theorem ordinaryIntegration_natural_conditional
    (hneg : FormsNegative.{u}) (hdegree : ExtendCochainMapDegree.{u})
    (hfield : PullbackChainField.{u}) :
    OrdinaryIntegrationNaturality.{u} := by
  intro n m M N _ _ S T f hf
  apply HomologicalComplex.Hom.ext
  funext j
  cases j with
  | negSucc k => exact (hneg T _ (Int.negSucc_lt_zero k)).1.eq_of_src _ _
  | ofNat q =>
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    let ω : (calculus T).forms q := (formsDegree T q).hom x
    have hpull : (formsDegree S q).hom ((pullbackFormsValue S T f hf).f (q : ℤ) x) =
        (pullbackChainValue S T f hf).map q ω := by
      exact congrArg (fun g => g x) (hdegree (pullbackChainValue S T f hf) q)
    change (ordinaryIntegrationValue S).f (q : ℤ) ((pullbackFormsValue S T f hf).f (q : ℤ) x) =
      (smoothCochainMap S T f hf).f (q : ℤ) ((ordinaryIntegrationValue T).f (q : ℤ) x)
    rw [integration_apply, integration_apply, hpull]
    apply smoothCochain_ext S
    intro σ
    let τ := postcomposeSimplex S T f hf σ
    have hcomp : (p104Simplex T τ).val = f ∘ (p104Simplex S σ).val := by
      funext z
      change (P202Specs.SingularChains.simplexEquiv (TopCat.of N) q
        ((TopCat.toSSet.map (underlyingMap S T f hf)).app (op ⦋q⦌) σ.val))
          (toBarycentric q z) = _
      rw [P202.SingularChains.simplexEquiv_postcomp]
      rfl
    have hn := IntegrationCochain.naturality.{u} S T (cotangent S) (cotangent T) f hf
      (SmoothManifolds.differential S T f hf) (SmoothManifolds.differential_spec S T f hf)
      ω.val (formBundle T q) ((calculus T).mem_forms _ _ |>.mp ω.property)
      (p104Simplex S σ) (hcomp ▸ (p104Simplex T τ).property)
    calc
      _ = IntegrationCochainData.simplexIntegral S (cotangent S)
          ((pullbackChainValue S T f hf).map q ω).val (p104Simplex S σ) :=
        integrationInDegree_evaluation S (intrinsicIntegration S) _ σ
      _ = IntegrationCochainData.simplexIntegral T (cotangent T) ω.val (p104Simplex T τ) := by
        have hb := congrArg (fun η =>
          IntegrationCochainData.simplexIntegral S (cotangent S) η (p104Simplex S σ))
          (hfield S T f hf q ω)
        exact hb.trans (hn.trans (congrArg _ (Subtype.ext hcomp.symm)))
      _ = evaluateSmoothCochain T (integrationInDegree T (intrinsicIntegration T) q ω) τ :=
        (integrationInDegree_evaluation T (intrinsicIntegration T) ω τ).symm
      _ = _ := (evaluate_smoothPullback S T f hf _ σ).symm

end Top03.DeRham

universe v8_closure_d3f670fa4140508b_u0
def _root_.«Top03».«DeRham».«ordinaryIntegration» : _root_.«Specs».«Top03».«DeRham».«OrdinaryIntegrationType».{v8_closure_d3f670fa4140508b_u0} :=
  @_root_.«Top03».«DeRham».«ordinaryIntegration_conditional».{v8_closure_d3f670fa4140508b_u0}
theorem _root_.«Top03».«DeRham».«ordinaryIntegration_evaluation» : _root_.«Specs».«Top03».«DeRham».«OrdinaryIntegrationEvaluation».{v8_closure_d3f670fa4140508b_u0} :=
  @_root_.«Top03».«DeRham».«ordinaryIntegration_evaluation_conditional».{v8_closure_d3f670fa4140508b_u0}
theorem _root_.«Top03».«DeRham».«ordinaryIntegration_natural» : _root_.«Specs».«Top03».«DeRham».«OrdinaryIntegrationNaturality».{v8_closure_d3f670fa4140508b_u0} :=
  @_root_.«Top03».«DeRham».«ordinaryIntegration_natural_conditional».{v8_closure_d3f670fa4140508b_u0} (@_root_.«Top03».«DeRham».«forms_negative».{v8_closure_d3f670fa4140508b_u0}) (@_root_.«Top03».«DeRham».«extendCochainMap_degree».{v8_closure_d3f670fa4140508b_u0}) (@_root_.«Top03».«DeRham».«pullbackChain_field».{v8_closure_d3f670fa4140508b_u0})
theorem _root_.«Top03».«DeRham».«ordinaryIntegration_quasiIso» : _root_.«Specs».«Top03».«DeRham».«OrdinaryIntegrationQuasiIso».{v8_closure_d3f670fa4140508b_u0} :=
  @_root_.«Top03».«DeRham».«ordinaryIntegration_quasiIso_conditional».{v8_closure_d3f670fa4140508b_u0} (@_root_.«Top03».«DeRham».«forms_negative».{v8_closure_d3f670fa4140508b_u0}) (@_root_.«Top03».«DeRham».«extendCochain_d».{v8_closure_d3f670fa4140508b_u0})
theorem _root_.«Top03».«DeRham».«smoothCochains_empty» : _root_.«Specs».«Top03».«DeRham».«SmoothCochainsEmpty».{v8_closure_d3f670fa4140508b_u0} :=
  @_root_.«Top03».«DeRham».«smoothCochains_empty_conditional».{v8_closure_d3f670fa4140508b_u0}
theorem _root_.«Top03».«DeRham».«smoothCochains_negative» : _root_.«Specs».«Top03».«DeRham».«SmoothCochainsNegative».{v8_closure_d3f670fa4140508b_u0} :=
  @_root_.«Top03».«DeRham».«smoothCochains_negative_conditional».{v8_closure_d3f670fa4140508b_u0}
