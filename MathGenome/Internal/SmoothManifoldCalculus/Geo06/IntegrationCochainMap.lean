import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.IntegrationCochainMap
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.CornerStokes
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.DeRhamComplex
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.SmoothSingularChains
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Comparison.IntegrationCochain

/-! The natural integration cochain map of C05.08. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000
noncomputable section

namespace Geo06.IntegrationCochainMap

open SmoothManifolds (ModelKind)
open SmoothManifolds.AtlasData SmoothManifolds.MapData SmoothManifolds.ModelData
  SmoothManifolds.BundleOperationsData SmoothManifolds.ExteriorData SmoothManifolds.DeRhamData
  SmoothManifolds.CornerData SmoothManifolds.CornerOrientationData
  SmoothManifolds.CornerStokesData SmoothManifolds.AmbientSimplexData
  SmoothManifolds.OrientationData SmoothManifolds.IntegrationCochainData
  SmoothManifolds.SimplexPullbackIntegral
open SmoothManifolds.SmoothSingularData hiding Simplex
open SmoothManifolds.CornerExamples (exists_positive_barycentric contDiff_barycentric
  contDiff_restoreBarycentric restore_omit)
open Set MeasureTheory
open Specs.Geo06.DeRhamComplex (CanonicalCalculus Pullback)
open Specs.Geo06.IntegrationCochainMap

attribute [local irreducible] SmoothManifolds.TangentData.smoothGermAlgebra
  SmoothManifolds.TangentData.pointDerivations

universe u

theorem simplex_boundary_null : simplex_boundary_nullType := by
  intro q
  let H (j : Fin (q+1)) (i : Fin q) :=
    simplexRestoreBarycentric j '' {y : Euclidean q | y i = 0}
  have hH (j : Fin (q+1)) (i : Fin q) : volume (H j i) = 0 := by
    apply addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
    · exact ((contDiff_restoreBarycentric j).differentiable (by simp)).differentiableOn
    · exact Geo06.CornerIntegration.coordinate_face_null q i
  apply measure_mono_null (t := ⋃ j, ⋃ i, H j i) ?_
    (measure_iUnion_null fun j => measure_iUnion_null (hH j))
  rintro x ⟨hx, hxi⟩
  let U : Set (Euclidean q) := ⋂ j : Fin (q+1), {y | 0 < simplexBarycentric y j}
  have hU : IsOpen U :=
    isOpen_iInter_of_finite (fun j => isOpen_lt continuous_const
      ((continuous_apply j).comp (contDiff_barycentric q).continuous))
  have hUs : U ⊆ simplexSet q := by
    intro y hy
    have hp := mem_iInter.mp hy
    exact ⟨fun i => le_of_lt (hp i.succ),
      le_of_lt (sub_pos.mp (hp 0))⟩
  have hb : ¬ ∀ j : Fin (q+1), 0 < simplexBarycentric x j := by
    intro hp
    exact hxi (interior_maximal hUs hU (mem_iInter.mpr hp))
  obtain ⟨j, hj⟩ := not_forall.mp hb
  have hjnonneg : 0 ≤ simplexBarycentric x j := by
    refine Fin.cases ?_ (fun i => ?_) j
    · exact sub_nonneg.mpr hx.2
    · exact hx.1 i
  have hz : simplexBarycentric x j = 0 := le_antisymm (le_of_not_gt hj) hjnonneg
  obtain ⟨k, hk⟩ := exists_positive_barycentric (⟨x, hx⟩ : Simplex q)
  have hjk : j ≠ k := by
    rintro rfl
    exact (ne_of_gt hk) hz
  obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq hjk
  apply mem_iUnion.mpr
  refine ⟨k, mem_iUnion.mpr ⟨i, simplexOmitBarycentric k x, ?_, restore_omit k x⟩⟩
  exact (congrArg (simplexBarycentric x) hi).trans hz

private theorem pullback_regular {n q r : ℕ} {a : ModelKind} {M : Type u}
    [TopologicalSpace M] {S : SmoothManifold n a M} {C : CotangentBundle S}
    (B : FormBundle C r) (ω : Field S r) (hω : IsForm B ω) (σ : SingularSimplex S q) :
    LocallyContDiffOn 1 (simplexSet q)
      (fun x => coordinatePullback (C := C) ω σ x.val) := by
  intro x
  obtain ⟨U, hU, hx, F, hF, hEq⟩ :=
    SmoothManifolds.SimplexPullbackIntegral.coordinatePullback_smooth B ω hω σ x
  exact ⟨U, hU, hx, F, hF.of_le (by simp), hEq⟩

theorem simplex_integral_agreement : simplex_integral_agreementType.{u} := by
  intro n q a M _ S C B ω hω σ R c h o ho
  let α := coordinatePullback (C := C) ω σ
  have hα := pullback_regular B ω hω σ
  obtain ⟨η, hη, hηcompact, hfields⟩ :=
    SmoothManifolds.AmbientSimplexStokes.ambient_regular_form_exists R c h α hα
  let ηc : CompactTopForm R :=
    ⟨η, fun d hd => SmoothManifolds.CornerStokesResults.regularForm_continuous η 1 hη d hd, hηcompact⟩
  have hbulk : ContinuousOn (ambientPullbackCoefficient S C ω σ) (simplexSet q) := by
    have ha := (SmoothManifolds.LocalStokesResults.localExtensions_contDiffOn hα).continuousOn
    have hcoeff := (ContinuousAlternatingMap.apply ℝ (Euclidean q) ℝ
      (SmoothManifolds.LocalStokesData.frame q)).continuous.comp_continuousOn ha
    apply hcoeff.congr
    intro x hx
    simp only [ambientPullbackCoefficient, hx, dite_true]
    exact (SmoothManifolds.SimplexPullbackIntegral.coordinatePullback_top ω σ ⟨x,hx⟩).symm
  have hsigned (j : Fin (q+1)) (p : (c j).2.source) :
      signValue (o.sign (c j) (h.mem_atlas j) p) *
        ηc.form.field (c j) (h.mem_atlas j) p (SmoothManifolds.LocalStokesData.frame q) =
          ambientPullbackCoefficient S C ω σ p.val.val := by
    change _ * η.field _ _ _ _ = _
    rw [hfields, SmoothManifolds.AmbientSimplexStokes.restore_fderiv]
    change _ * α p.val.val
      (fun i => (SmoothManifolds.AmbientSimplexStokes.restoreAffine j).contLinear
        (SmoothManifolds.LocalStokesData.frame q i)) = _
    rw [SmoothManifolds.CornerStokesResults.evaluate_frame_comp, ho]
    change (-1 : ℝ)^j.val *
      (α p.val.val (SmoothManifolds.LocalStokesData.frame q) *
        LinearMap.det (SmoothManifolds.AmbientSimplexStokes.restoreAffine j).contLinear.toLinearMap) = _
    rw [SmoothManifolds.AmbientSimplexStokes.restore_contLinear_det]
    calc
      (-1 : ℝ)^j.val * (_ * (-1)^j.val) =
          α p.val.val (SmoothManifolds.LocalStokesData.frame q) * ((-1 : ℝ)^j.val * (-1)^j.val) := by ring
      _ = α p.val.val (SmoothManifolds.LocalStokesData.frame q) := by
        rw [← mul_pow]
        norm_num
      _ = _ := by
        simpa only [ambientPullbackCoefficient, p.val.property, dite_true] using
          SmoothManifolds.SimplexPullbackIntegral.coordinatePullback_top ω σ p.val
  refine ⟨ηc, fun j p => hfields j _ p, ?_, ?_⟩
  · exact SmoothManifolds.AmbientSimplexStokes.integral_eq_simplex_of_signed_field h o _
      (Geo06.CornerIntegration.integral_spec o) ηc _ hsigned
      (SmoothManifolds.AmbientSimplexStokes.simplex_isCompact q) hbulk SmoothManifolds.AmbientSimplexStokes.abs_restore_fderiv_det
  · have hi : IntegrableOn (ambientPullbackCoefficient S C ω σ) (simplexSet q) volume :=
      hbulk.integrableOn_compact (SmoothManifolds.AmbientSimplexStokes.simplex_isCompact q)
    have heq := integral_inter_add_sdiff (t := interior (simplexSet q))
      isOpen_interior.measurableSet hi
    rw [setIntegral_measure_zero _ (simplex_boundary_null q), add_zero,
      inter_eq_right.mpr interior_subset] at heq
    exact heq.symm

theorem zero_normalization : zero_normalizationType.{u} :=
  SmoothManifolds.SimplexPullbackIntegral.simplexIntegral_zero

/-- Transport the ordered-face formula through the canonical corner integral
and the actual resolved-boundary Stokes theorem. -/
private theorem ambient_stokes (q : ℕ) (α : SmoothManifolds.LocalStokesData.CoordinateForm (q+1) q)
    (hα : LocallyContDiffOn 1 (simplexSet (q+1)) (fun x => α x.val)) :
    (∫ x in simplexSet (q+1), bulkCoefficient α x) =
      ∑ j : Fin (q+2), (-1 : ℝ)^j.val * ∫ y in simplexSet q, faceCoefficient α j y := by
  obtain ⟨S, c, hatlas, hc, _, _, _, o, hsign, _⟩ :=
    Geo06.SmoothSingularChains.simplexGeometry (q+1)
  have hchart : IsSimplexChartFamily S c :=
    ⟨hatlas, fun j => (hc j).1, fun j => (hc j).2.1, fun j => (hc j).2.2.1,
      fun j => (hc j).2.2.2.1, fun j => (hc j).2.2.2.2.1, fun j => (hc j).2.2.2.2.2⟩
  obtain ⟨ω, hω, hcompact, hfields⟩ :=
    SmoothManifolds.AmbientSimplexStokes.ambient_regular_form_exists S c hchart α hα
  obtain ⟨T, b, hb, _, η, β, _, hd, _, _, hr, _, hst, _, _⟩ :=
    Geo06.CornerStokes.stokes S o ω hω hcompact
  have hsign' (j : Fin (q+2)) (p : (c j).2.source) :=
    hsign j (hchart.mem_atlas j) p
  have hfields' (j : Fin (q+2)) (p : (c j).2.source) :
      ω.field (c j) (hchart.mem_atlas j) p =
        (α p.val.val).compContinuousLinearMap (SmoothManifolds.AmbientSimplexStokes.restoreAffine j).contLinear := by
    simpa only [SmoothManifolds.AmbientSimplexStokes.restore_fderiv] using hfields j (hchart.mem_atlas j) p
  have hbulk := SmoothManifolds.AmbientSimplexStokes.simplex_bulk_integral hchart o hsign' _
    (Geo06.CornerIntegration.integral_spec o) α hα ω hfields' η hd
  have hboundary := SmoothManifolds.AmbientSimplexStokes.simplex_boundary_integral hchart o hsign' T b hb _
    (Geo06.CornerIntegration.integral_spec b) α hα ω hfields' β hr
  exact hbulk.symm.trans (hst.trans hboundary)

theorem simplex_stokes : simplex_stokesType.{u} := by
  intro n q a M _ S C B K ω σ
  let α := coordinatePullback (C := C) ω.val σ
  have hω := (K.mem_forms q ω.val).mp ω.property
  have hstokes := ambient_stokes q α (pullback_regular (B q) ω.val hω σ)
  let τ : Fin (q+2) → SingularSimplex S q := fun j =>
    ⟨σ.val ∘ face j, SmoothManifolds.SmoothSingular.smooth_face σ.property j⟩
  refine ⟨τ, fun _ => rfl, ?_⟩
  have hbulk : simplexIntegral S C (K.d q ω).val σ =
      ∫ x in simplexSet (q+1), bulkCoefficient α x := by
    apply setIntegral_congr_fun (SmoothManifolds.AmbientSimplexStokes.simplex_isCompact _).measurableSet
    intro x hx
    simp only [ambientPullbackCoefficient, hx, dite_true]
    unfold bulkCoefficient α
    rw [SmoothManifolds.SimplexPullbackIntegral.coordinatePullback_derivative B K ω.val hω σ ⟨x,hx⟩]
    exact (SmoothManifolds.SimplexPullbackIntegral.coordinatePullback_top (K.D q ω.val) σ ⟨x,hx⟩).symm
  rw [hbulk, hstokes]
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  apply setIntegral_congr_fun (SmoothManifolds.AmbientSimplexStokes.simplex_isCompact _).measurableSet
  intro y hy
  simp only [ambientPullbackCoefficient, hy, dite_true]
  have hface := SmoothManifolds.SimplexPullbackIntegral.coordinatePullback_precompose (C := C)
    ω.val σ (face j) (faceAmbient j) (SmoothManifolds.SmoothSingular.faceAmbient_smooth j)
    (SmoothManifolds.SmoothSingular.face_val j) (τ j).property ⟨y,hy⟩
  rw [← SmoothManifolds.SimplexPullbackIntegral.coordinatePullback_top ω.val (τ j) ⟨y,hy⟩]
  rw [show coordinatePullback (C := C) ω.val (τ j) y =
      (α (face j ⟨y,hy⟩).val).compContinuousLinearMap (fderiv ℝ (faceAmbient j) y) from hface]
  rfl

theorem integration_cohomology_exists : integration_cohomology_existsType.{u} := by
  intro n a M _ S C B K
  let I := SmoothManifolds.IntegrationCochain.integrationMapOfStokes (K := K.val)
    (fun q ω σ => SmoothManifolds.SimplexPullbackIntegral.simplexIntegral_integrable
      (B q) ω.val ((K.val.mem_forms q ω.val).mp ω.property) σ)
    (fun _ ω σ => simplex_stokes S C B K.val ω σ)
  exact ⟨I, SmoothManifolds.IntegrationCochain.cohomology_exists S C B K.val I⟩

theorem cochain_naturality : cochain_naturalityType.{u} := by
  intro n m a b M N _ _ S T C A B E K J I H f hf P q ω
  exact SmoothManifolds.IntegrationCochain.integrationMap_pullback
    S T C A B E K.val J.val I H f hf
    (Specs.Geo06.TangentDifferential.differentialValue S T f hf)
    (Geo06.TangentDifferential.differential_spec S T f hf) q ω (P.forms q ω) (P.forms_apply q ω)

theorem singular_pullback_exists : singular_pullback_existsType.{u} :=
  SmoothManifolds.IntegrationCochain.singular_pullback_exists

theorem cohomology_naturality : cohomology_naturalityType.{u} := by
  intro n m a b M N _ _ S T C A B E K J I H F G hF hG f hf P Q hQ q x
  refine Submodule.Quotient.induction_on _ x ?_
  intro ω
  let η := Pullback.closed P q ω
  obtain ⟨c, hc, hGω⟩ := hG q ω
  obtain ⟨d, hd, hFη⟩ := hF q η
  obtain ⟨e, he, hQc⟩ := hQ q c
  have hde : d = e := Subtype.ext (calc
    d.val = I.map q (P.forms q ω.val) := hd
    _ = cochainMap S T f q (H.map q ω.val) := cochain_naturality I H P q ω.val
    _ = e.val := (he.trans (congrArg (cochainMap S T f q) hc)).symm)
  change F q (Pullback.cohomologyValue P q (J.val.classOf q ω)) = Q q (G q (J.val.classOf q ω))
  rw [Geo06.DeRhamComplex.pullback_class, hFη, hGω, hQc, hde]

theorem natural_pullbacks : natural_pullbacksType.{u} := by
  intro n m a b M N _ _ S T C A B E K J I H F G hF hG f hf
  let P := Geo06.DeRhamComplex.pullback K J f hf
  obtain ⟨Q, hQ⟩ := singular_pullback_exists S T f hf
  exact ⟨P, Q, hQ, cochain_naturality I H P, cohomology_naturality I H F G hF hG P Q hQ⟩

end Geo06.IntegrationCochainMap
