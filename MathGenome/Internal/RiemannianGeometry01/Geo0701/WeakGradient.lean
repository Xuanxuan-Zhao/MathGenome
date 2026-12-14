import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.WeakGradient
import MathGenome.Internal.RiemannianGeometry01.Geo0701.C0109
import MathGenome.Internal.LinearPDE.P201.Heat.DistributionRegularity
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.PolarVolumeIntegration

import MathGenome.Internal.RiemannianGeometry01.Geo0701.WeakGradientField
noncomputable section

-- The canonical volume uses the Borel measurable space on the manifold.
set_option linter.style.haveILetI false

open Set TopologicalSpace MeasureTheory Filter
open SmoothManifolds.TangentData SmoothManifolds.AtlasData
open SmoothManifolds.BundleOperationsData SmoothManifolds.FrameData
open P202.MetricData P202.ConnectionData P202.LeviCivitaData P202.ScalarData
open Geo0701.WeakLaplacianSpec Geo0701.WeakGradientSpec
open scoped ContDiff Topology CompactlySupported

namespace Geo0701.WeakGradient

universe u

private theorem restrict_partial {n : ℕ} {V Ω : P201Specs.Domain n} (h : V ≤ Ω)
    (i : Fin n) (T : P201Specs.Distribution ℝ Ω) :
    P102.U4.restrictDistribution h (P201Specs.distributionDerivative {i} T) =
      P201Specs.distributionDerivative {i} (P102.U4.restrictDistribution h T) := by
  ext φ
  simp only [P201Specs.distributionDerivative, P102.U4.restrictDistribution,
    P102.U4.distributionPartial, ContinuousLinearMap.comp_apply, smul_apply]
  congr 2
  ext x
  simp only [P102.U4.zeroExtension, TestFunction.monoCLM_apply, le_refl, true_and, h, ite_true]
  simp only [Multiset.sort_singleton]
  change P102.U4.testPartialWord Ω [i] (P102.U4.zeroExtension ℝ h φ) x =
    P102.U4.testPartialWord V [i] φ x
  rw [show ⇑(P102.U4.testPartialWord Ω [i] (P102.U4.zeroExtension ℝ h φ)) =
    _ from P102.U4.testPartialWord_coe Ω [i] _,
    show ⇑(P102.U4.testPartialWord V [i] φ) = _ from P102.U4.testPartialWord_coe V [i] φ]
  rw [show ⇑(P102.U4.zeroExtension ℝ h φ) = ⇑φ from
    funext (P102.U4.zeroExtensionProperties n ℝ V Ω h φ).1]

theorem gradient_restrict_conditional : gradient_restrictType.{u} := by
  intro n M _ S g U V f G hVU hG c
  have h : chartDomain c V ≤ chartDomain c U := fun _ hx => ⟨hx.1, hVU hx.2⟩
  obtain ⟨hf, hh⟩ := hG c
  refine ⟨hf.mono_set h, fun i => ?_⟩
  obtain ⟨hcomp, hcov, heq⟩ := hh i
  refine ⟨hcomp.mono_set h, hcov.mono_set h, ?_⟩
  have hr := congrArg (P102.U4.restrictDistribution h) heq
  rwa [restrict_partial h i, P201.Heat.regularDistribution_restrict h hf,
    P201.Heat.regularDistribution_restrict h hcov] at hr

private theorem weak_gradient_const {n : ℕ} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n .euclidean M} (g : RiemannianMetric S) (U : Opens M) (a : ℝ) :
    isWeakGradient g U (fun _ => a) (fun _ => 0) := by
  intro c
  let Ω := chartDomain c U
  have hcomp (i : Fin n) (x : Ω) :
      (((tangentBundle S).trivialization c) ⟨(chart c).symm x, 0⟩).2 i = 0 := by
    have hp : (chart c).symm x ∈ c.val.source := (chart c).map_target x.property.1
    exact (congrFun ((tangentRealization S).coordinates
      c _ hp 0) i).trans (by simp)
  have hconst : LocallyIntegrableOn (fun _ : P201Specs.Space n => a) Ω volume :=
    continuous_const.continuousOn.locallyIntegrableOn Ω.isOpen.measurableSet
  refine ⟨hconst, fun i => ?_⟩
  dsimp only
  simp only [map_zero, LinearMap.zero_apply]
  refine ⟨locallyIntegrableOn_zero.congr
    ((ae_restrict_mem Ω.isOpen.measurableSet).mono fun x hx => (hcomp i ⟨x, hx⟩).symm),
    locallyIntegrableOn_zero, ?_⟩
  exact (P102.U4.derivative_classicalCompatibility n ℝ Ω {i} (fun _ => a)
      contDiffOn_const).trans (by
    change P201Specs.regularDistribution Ω (P201.multiPartial (fun _ => a) {i}) = _
    rw [P201.Heat.multiPartial_singleton]
    have hz : (fun x : P201Specs.Space n => fderiv ℝ (fun _ : P201Specs.Space n => a) x
        (P201.coordinate n i)) = 0 := by
      funext x
      simp
    rw [hz]
    rfl)

theorem constants_conditional : constantsType.{u} := by
  intro n M _ S g U a
  letI : MeasurableSpace M := borel M
  have hG := weak_gradient_const g U a
  refine ⟨hG, locallyIntegrableOn_zero, fun _ => 0, hG, ?_⟩
  intro φ _
  have hz : testPairing g (fun _ => 0) φ = 0 := by
    funext p
    simp [testPairing]
  rw [hz]
  simp only [Pi.zero_apply, zero_mul, integral_zero, neg_zero]
  exact ⟨integrableOn_zero, integrableOn_zero, trivial⟩

section Supports

open SmoothManifolds.ModelData

variable {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}

private theorem gradient_support_subset (g : RiemannianMetric S) (φ : GlobalSmooth S) :
    sectionSupport (gradient g φ).val ⊆ tsupport φ.val := by
  apply closure_minimal _ isClosed_closure
  intro p hp
  by_contra hφ
  have he : φ.val =ᶠ[𝓝 p] 0 := by
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hφ] with q hq
    by_contra hn
    exact hq (subset_closure hn)
  apply hp
  apply (musical g p).injective
  ext v
  simp only [P202.Geometry.ScalarCalculus.musical_apply, map_zero, LinearMap.zero_apply]
  rw [P202.Geometry.ScalarCalculus.gradient_pairing]
  have hg : scalarGerm S φ.val p = 0 := by
    apply Subtype.ext
    have hf := (SmoothManifolds.mem_globalSmoothAlgebra_iff S φ.val).mp φ.property
    simp only [scalarGerm, dite_eq_left (hf p)]
    exact Filter.Germ.coe_eq.mpr he
  unfold scalarDerivative
  rw [hg]
  change v.val 0 = 0
  exact map_zero _

private theorem phi_zero_outside {V : Opens M} {φ : GlobalSmooth S} (hφ : isTest V φ)
    {p : M} (hp : p ∉ V) : φ.val p = 0 := by
  by_contra hn
  exact hp (hφ.2 (subset_closure hn))

private theorem pairing_zero_outside (g : RiemannianMetric S)
    (G : (p : M) → TangentSpace S p) {V : Opens M}
    {φ : GlobalSmooth S} (hφ : isTest V φ)
    {p : M} (hp : p ∉ V) : testPairing g G φ p = 0 := by
  have hz : (gradient g φ).val p = 0 := by
    by_contra hn
    exact hp (hφ.2 (gradient_support_subset g φ (subset_closure hn)))
  simp [testPairing, hz]

theorem laplacian_restrict_conditional : laplacian_restrictType.{u} := by
  intro n M _ S _ g U V f h _ _ hVU
  letI : MeasurableSpace M := borel M
  letI : BorelSpace M := ⟨rfl⟩
  let μ := P202.CutNullData.volume g
  have htest (φ : GlobalSmooth S) (hφ : isTest V φ) : isTest U φ :=
    ⟨hφ.1, hφ.2.trans hVU⟩
  have hpair (G : (p : M) → TangentSpace S p)
      (φ : GlobalSmooth S) (hφ : isTest V φ) :
      (∫ p in (V : Set M), testPairing g G φ p ∂μ) =
        ∫ p in (U : Set M), testPairing g G φ p ∂μ :=
    (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero U.isOpen.measurableSet hVU
      (fun _ hp => pairing_zero_outside g G hφ hp.2)).symm
  have hrhs (φ : GlobalSmooth S) (hφ : isTest V φ) :
      (∫ p in (V : Set M), h p * φ.val p ∂μ) =
        ∫ p in (U : Set M), h p * φ.val p ∂μ :=
    (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (f := fun p => h p * φ.val p)
      U.isOpen.measurableSet hVU (fun _ hp => by simp [phi_zero_outside hφ hp.2])).symm
  constructor
  · rintro ⟨hh, G, hG, htests⟩
    refine ⟨hh.mono_set hVU, G, gradient_restrict_conditional g U V f G hVU hG, ?_⟩
    intro φ hφ hn
    have hn' : ∀ p ∈ U, 0 ≤ φ.val p := by
      intro p _
      by_cases hp : p ∈ V
      · exact hn p hp
      · simp [phi_zero_outside hφ hp]
    obtain ⟨hi, hj, hle⟩ := htests φ (htest φ hφ) hn'
    refine ⟨hi.mono_set hVU, hj.mono_set hVU, ?_⟩
    change -(∫ p in (V : Set M), testPairing g G φ p ∂μ) ≤ _
    rw [hpair G φ hφ, hrhs φ hφ]
    exact hle
  · rintro ⟨hh, G, hG, htests⟩
    refine ⟨hh.mono_set hVU, G, gradient_restrict_conditional g U V f G hVU hG, ?_⟩
    intro φ hφ
    obtain ⟨hi, hj, heq⟩ := htests φ (htest φ hφ)
    refine ⟨hi.mono_set hVU, hj.mono_set hVU, ?_⟩
    change -(∫ p in (V : Set M), testPairing g G φ p ∂μ) = _
    rw [hpair G φ hφ, hrhs φ hφ]
    exact heq

end Supports

section CoordinateTest

open SmoothManifolds.ModelData
open P202.Geometry.GreenDivergenceCore.ChartModel

variable {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}

/-- The Euclidean integration by parts identity used for the weighted components
of a test vector field. Both integrands are integrable by local integrability
on the test's compact support. -/
private theorem integrate_weak_partial {Ω : P201Specs.Domain n}
    {f b : P201Specs.Space n → ℝ} (hf : LocallyIntegrableOn f Ω volume)
    (hb : LocallyIntegrableOn b Ω volume) (i : Fin n)
    (h : P201Specs.distributionDerivative {i} (P201Specs.regularDistribution Ω f) =
      P201Specs.regularDistribution Ω b)
    (ψ : P201Specs.Test ℝ Ω) :
    IntegrableOn (fun x => b x * ψ x) Ω volume ∧
    IntegrableOn (fun x => f x * fderiv ℝ ψ x (P201Specs.coordinate n i)) Ω volume ∧
    -(∫ x in (Ω : Set (P201Specs.Space n)), b x * ψ x) =
      ∫ x in (Ω : Set (P201Specs.Space n)), f x * fderiv ℝ ψ x (P201Specs.coordinate n i) := by
  let ψi := P102.U4.testPartialWord Ω [i] ψ
  have hi : ∀ x, ψi x = fderiv ℝ ψ x (P201Specs.coordinate n i) :=
    congrFun (P102.U4.testPartialWord_coe Ω [i] ψ)
  have hbi := (ψ.integrable_bilin (ContinuousLinearMap.mul ℝ ℝ) hb).integrableOn (s := (Ω : Set (P201Specs.Space n)))
  have hfi := (ψi.integrable_bilin (ContinuousLinearMap.mul ℝ ℝ) hf).integrableOn (s := (Ω : Set (P201Specs.Space n)))
  change IntegrableOn (fun x => ψ x * b x) Ω volume at hbi
  change IntegrableOn (fun x => ψi x * f x) Ω volume at hfi
  simp_rw [hi] at hfi
  refine ⟨by simpa only [mul_comm] using hbi, by simpa only [mul_comm] using hfi, ?_⟩
  have he := congrArg (fun T : P201Specs.Distribution ℝ Ω => T ψ) h
  simp only [P201Specs.distributionDerivative, P102.U4.distributionPartial,
    Multiset.sort_singleton, Multiset.card_singleton, pow_one, smul_apply,
    ContinuousLinearMap.comp_apply, smul_eq_mul, neg_one_mul] at he
  rw [P102.U4.regular_pairing n ℝ Ω f hf, P102.U4.regular_pairing n ℝ Ω b hb] at he
  rw [← he, neg_neg]
  exact integral_congr_ae (Eventually.of_forall fun x => congrArg (f x * ·) (hi x))

end CoordinateTest

section Volume

open SmoothManifolds.ModelData SmoothManifolds.TangentBundleData
open P202.Geometry.PolarVolumeDensity
open scoped ENNReal

variable {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}

private theorem volume_chart (g : RiemannianMetric S) (c : TangentIndex S) (U : Opens M)
    : letI : MeasurableSpace M := borel M
    ∃ D : P201Specs.Space n → ℝ≥0∞, Measurable D ∧
      (∀ x ∈ (chart c).target, D x = ENNReal.ofReal (chartDensity g c x)) ∧
      Measure.map (chart c)
        ((P202.CutNullData.volume g).restrict ((chart c).source ∩ (U : Set M))) =
        (volume.restrict (chartDomain c U)).withDensity D := by
  classical
  letI : MeasurableSpace M := borel M
  letI : BorelSpace M := ⟨rfl⟩
  let μ := P202.CutNullData.volume g
  have h := P202.Geometry.PolarVolumeIntegration.volume_properties g
  letI : μ.Regular := h.1
  let t := chart c
  let v : t.source → M := Subtype.val
  let e : t.source → P201Specs.Space n := t ∘ v
  have he : MeasurableEmbedding e :=
    (MeasurableEmbedding.subtype_coe t.open_target.measurableSet).comp
      t.toHomeomorphSourceTarget.toMeasurableEquiv.measurableEmbedding
  have heRange : range e = t.target := by
    ext x
    constructor
    · rintro ⟨p, rfl⟩
      exact t.map_source p.property
    · intro hx
      exact ⟨⟨t.symm x, t.map_target hx⟩, t.right_inv hx⟩
  let J : t.source → ℝ≥0∞ := fun p => ENNReal.ofReal (rho g c p)
  have hJ : Measurable J := by
    apply Continuous.measurable
    apply ENNReal.continuous_ofReal.comp
    apply continuous_iff_continuousAt.mpr
    intro p
    have hp : p.val ∈ (tangentBundle S).baseSet c := by
      rw [(tangentRealization S).baseSet c]
      exact p.property
    have hr : ContinuousAt (rho g c) (p : M) :=
      (P202.Geometry.ScalarCalculus.rho_smooth g c ⟨p, hp⟩).1
    exact hr.comp (continuous_subtype_val.continuousAt (x := p))
  let D : P201Specs.Space n → ℝ≥0∞ := Function.extend e J 0
  have hD : Measurable D := he.measurable_extend hJ measurable_const
  have hDe (p : t.source) : D (e p) = J p := he.injective.extend_apply J 0 p
  refine ⟨D, hD, ?_, ?_⟩
  · intro x hx
    simpa only [e, Function.comp_apply, v, t.right_inv hx, J, chartDensity, ChartDensityType]
      using hDe ⟨t.symm x, t.map_target hx⟩
  have hv : MeasurableEmbedding v := MeasurableEmbedding.subtype_coe t.open_source.measurableSet
  have heOld : (fun p : c.val.source => (c.val p.val).val) =
      WithLp.ofLp ∘ e := rfl
  have hvol : (volume : Measure (P201Specs.Space n)).comap e =
      (volume : Measure (Euclidean n)).comap (WithLp.ofLp ∘ e) := by
    rw [← Measure.comap_comap (fun _ hs => he.measurableSet_image.mpr hs)
      (WithLp.ofLp_injective 2) (fun _ hs => (PiLp.homeomorph 2
        (fun _ : Fin n => ℝ)).toMeasurableEquiv.measurableEmbedding.measurableSet_image.mpr hs)]
    have hvol' : (volume : Measure (Euclidean n)).comap
        (WithLp.ofLp : P201Specs.Space n → Euclidean n) = volume := by
      calc
        _ = Measure.map (WithLp.toLp 2) (volume : Measure (Euclidean n)) :=
          (MeasurableEquiv.map_symm (PiLp.homeomorph 2
            (fun _ : Fin n => ℝ)).toMeasurableEquiv).symm
        _ = _ := (PiLp.volume_preserving_toLp (Fin n)).map_eq
    rw [hvol']
  have hcmap : μ.comap v = (volume.comap e).withDensity J := by
    rw [hvol, ← heOld]
    have h := riemannianMeasure_chart_comap g μ h.2.2 (tangentStructure S).fiberCoordinates
      c.val c.property
    refine h.trans (congrArg (fun (j : t.source → ℝ≥0∞) =>
      (volume.comap (fun p : t.source => (c.val p.val).val)).withDensity j) ?_)
    funext p
    exact congrArg ENNReal.ofReal
      (P202.Geometry.GreenDivergenceCore.LocalAnalytic.densityCoefficient_rho g c p p.property)
  have hm : Measure.map t (μ.restrict t.source) = (volume.restrict t.target).withDensity D := by
    rw [← map_comap_subtype_coe t.open_source.measurableSet]
    rw [AEMeasurable.map_map_of_aemeasurable (by
      rw [map_comap_subtype_coe t.open_source.measurableSet]
      exact t.continuousOn.aemeasurable t.open_source.measurableSet) hv.measurable.aemeasurable]
    change Measure.map e (μ.comap v) = _
    rw [hcmap, show J = fun p => D (e p) from funext (fun p => (hDe p).symm),
      map_withDensity_comp _ _ he.measurable _ hD, he.map_comap, heRange]
  have hΩ : MeasurableSet (chartDomain c U : Set (P201Specs.Space n)) :=
    (chartDomain c U).isOpen.measurableSet
  have hm' := congrArg (fun m : Measure (P201Specs.Space n) =>
    m.restrict (chartDomain c U)) hm
  rw [Measure.restrict_map_of_aemeasurable
    (t.continuousOn.aemeasurable t.open_source.measurableSet) hΩ,
    Measure.restrict_restrict' t.open_source.measurableSet, restrict_withDensity hΩ,
    Measure.restrict_restrict hΩ] at hm'
  have hΩt : (chartDomain c U : Set (P201Specs.Space n)) ∩ t.target =
      (chartDomain c U : Set (P201Specs.Space n)) :=
    inter_eq_left.mpr (fun _ hx => hx.1)
  rw [hΩt] at hm'
  have heq : t.source ∩ t ⁻¹' (chartDomain c U : Set (P201Specs.Space n)) =
        t.source ∩ (U : Set M) := by
      ext p
      constructor
      · rintro ⟨hp, _, h⟩
        change t.symm (t p) ∈ (U : Set M) at h
        rw [t.left_inv hp] at h
        exact ⟨hp, h⟩
      · rintro ⟨hp, h⟩
        refine ⟨hp, t.map_source hp, ?_⟩
        change t.symm (t p) ∈ (U : Set M)
        rw [t.left_inv hp]
        exact h
  simpa only [inter_comm (t ⁻¹' (chartDomain c U : Set (P201Specs.Space n))), heq] using hm'

end Volume

section WeightedTests

open SmoothManifolds.ModelData
open P202.Geometry.GreenDivergenceCore.ChartModel
open P202.Geometry.GreenDivergenceCore.LocalAnalytic

variable {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}

private theorem weighted_component_test (g : RiemannianMetric S) (X : Field S)
    (U : Opens M) (c : TangentIndex S)
    (hK : IsCompact (sectionSupport X.val))
    (hc : sectionSupport X.val ⊆ (chart c).source)
    (hU : sectionSupport X.val ⊆ U) (i : Fin n) :
    ∃ ψ : P201Specs.Test ℝ (chartDomain c U),
      (∀ p ∈ (chart c).source, ψ (chart c p) = rho g c p * component c X i p) ∧
      ∀ p ∈ (chart c).source,
        fderiv ℝ ψ (chart c p) (P201Specs.coordinate n i) =
          coordinateDerivative c i (fun q => rho g c q * component c X i q) p := by
  let W : M → ℝ := fun q => rho g c q * component c X i q
  let F := chartFunction c.val W
  let L := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)
  let ψ : P201Specs.Space n → ℝ := F ∘ L
  let K := sectionSupport X.val
  have hKimage : IsCompact (chart c '' K) :=
    hK.image_of_continuousOn ((chart c).continuousOn.mono hc)
  have hsupp : Function.support F ⊆ (fun p => (c.val p).val) '' K :=
    (chartFunction_compact_container c.val W K hK hc (weightedComponent_zero g X c i)).2
  have hsuppψ : tsupport ψ ⊆ chart c '' K := by
    apply closure_minimal _ hKimage.isClosed
    intro x hx
    obtain ⟨p, hp, he⟩ := hsupp hx
    exact ⟨p, hp, L.injective he⟩
  have hF : ContDiff ℝ ∞ F := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    let y : ModelSpace n .euclidean := ⟨x, mem_univ x⟩
    by_cases hy : y ∈ c.val.target
    · let p := c.val.symm y
      have hp : p ∈ c.val.source := c.val.map_target hy
      have hs := weightedComponent_smooth g X c i p hp
      obtain ⟨O, hO, hpO, H, hH, he⟩ := hs.2 c.val c.property hp
      have heq : (c.val p).val = x := congrArg Subtype.val (c.val.right_inv hy)
      have hFH := chartFunction_germ c.val W p hp H he
      rw [heq] at hpO hFH
      change F =ᶠ[𝓝[univ] x] H at hFH
      rw [nhdsWithin_univ] at hFH
      exact (hH.contDiffAt (hO.mem_nhds hpO)).congr_of_eventuallyEq hFH
    · obtain ⟨himage, hsub⟩ := chartFunction_compact_container c.val W K hK hc
        (weightedComponent_zero g X c i)
      have hx : x ∉ (fun p => (c.val p).val) '' K := by
        rintro ⟨p, hp, he⟩
        exact hy ((Subtype.ext he : c.val p = y) ▸ c.val.map_source (hc hp))
      apply contDiffAt_const.congr_of_eventuallyEq
      filter_upwards [himage.isClosed.isOpen_compl.mem_nhds hx] with z hz
      by_contra hn
      exact hz (hsub hn)
  have hψ : ContDiff ℝ ∞ ψ := hF.comp L.contDiff
  have hψsupp : tsupport ψ ⊆ chartDomain c U := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := hsuppψ hx
    exact ⟨(chart c).map_source (hc hp),
      by change (chart c).symm (chart c p) ∈ (U : Set M)
         rw [(chart c).left_inv (hc hp)]
         exact hU hp⟩
  let test : P201Specs.Test ℝ (chartDomain c U) :=
    ⟨ψ, hψ, hKimage.of_isClosed_subset isClosed_closure hsuppψ, hψsupp⟩
  refine ⟨test, ?_, ?_⟩
  · intro p hp
    exact chartFunction_at c.val W ⟨p, hp⟩
  · intro p hp
    change fderiv ℝ (F ∘ L) (chart c p) (P201Specs.coordinate n i) = _
    rw [fderiv_comp _ (hF.differentiable (by simp) _) (L.differentiableAt)]
    change fderiv ℝ F (c.val p).val
        (fderiv ℝ (⇑L) (chart c p) (P201Specs.coordinate n i)) = _
    rw [L.fderiv]
    have hL : L (P201Specs.coordinate n i) = Pi.single i 1 := by
      change WithLp.ofLp (EuclideanSpace.basisFun (Fin n) ℝ i) = _
      rw [EuclideanSpace.basisFun_apply]
      rfl
    rw [show L.toContinuousLinearMap (P201Specs.coordinate n i) = _ from hL]
    simpa only [show modelSet n .euclidean = univ from rfl, fderivWithin_univ]
      using chartFunction_coordinateDerivative c p hp i (weightedComponent_smooth g X c i p hp)

end WeightedTests

section VectorTests

open SmoothManifolds.ModelData SmoothManifolds.PartitionData
open P202.Geometry.GreenDivergenceCore
open P202.Geometry.GreenDivergenceCore.LocalAnalytic
open scoped ENNReal

variable {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}

private theorem transport_chart_integral (g : RiemannianMetric S) (c : TangentIndex S)
    (U : Opens M) (F : M → ℝ) :
    letI : MeasurableSpace M := borel M
    IntegrableOn (fun x => chartDensity g c x * F ((chart c).symm x))
        (chartDomain c U) volume →
    IntegrableOn F ((chart c).source ∩ (U : Set M)) (P202.CutNullData.volume g) ∧
      (∫ p in (chart c).source ∩ (U : Set M), F p ∂P202.CutNullData.volume g) =
        ∫ x in (chartDomain c U : Set (P201Specs.Space n)),
          chartDensity g c x * F ((chart c).symm x) := by
  letI : MeasurableSpace M := borel M
  letI : BorelSpace M := ⟨rfl⟩
  intro hF
  let t := chart c
  let μ := (P202.CutNullData.volume g).restrict (t.source ∩ (U : Set M))
  let ν : Measure (P201Specs.Space n) := volume.restrict (chartDomain c U)
  obtain ⟨D, hD, hDe, hmap⟩ := volume_chart g c U
  have hx := ae_restrict_mem (chartDomain c U).isOpen.measurableSet (μ := volume)
  have ht : AEMeasurable t μ :=
    (t.continuousOn.mono inter_subset_left).aemeasurable
      (t.open_source.inter U.isOpen).measurableSet
  have hDfin : ∀ᵐ x ∂ν, D x < ⊤ := hx.mono fun x h => by
    rw [hDe x h.1]
    exact ENNReal.ofReal_lt_top
  have he : (fun x => (D x).toReal • F (t.symm x)) =ᵐ[ν]
      fun x => chartDensity g c x * F (t.symm x) := hx.mono fun x h => by
    change (D x).toReal • F (t.symm x) = rho g c (t.symm x) * F (t.symm x)
    rw [hDe x h.1]
    change (ENNReal.ofReal (rho g c (t.symm x))).toReal • F (t.symm x) = _
    rw [ENNReal.toReal_ofReal (show 0 ≤ rho g c (t.symm x) from Real.sqrt_nonneg _),
      smul_eq_mul]
  have hFi : Integrable (F ∘ t.symm) (Measure.map t μ) := by
    rw [show Measure.map t μ = ν.withDensity D from hmap]
    exact (integrable_withDensity_iff_integrable_smul' hD hDfin).mpr (hF.congr he.symm)
  have hleft : (F ∘ t.symm) ∘ t =ᵐ[μ] F :=
    (ae_restrict_mem (t.open_source.inter U.isOpen).measurableSet).mono fun p hp =>
      congrArg F (t.left_inv hp.1)
  refine ⟨(hFi.comp_aemeasurable ht).congr hleft, ?_⟩
  change (∫ p, F p ∂μ) = _
  calc
    (∫ p, F p ∂μ) = ∫ p, (F ∘ t.symm) (t p) ∂μ := integral_congr_ae hleft.symm
    _ = ∫ x, (F ∘ t.symm) x ∂Measure.map t μ := (integral_map ht hFi.1).symm
    _ = ∫ x, (D x).toReal • F (t.symm x) ∂ν := by
      rw [show Measure.map t μ = ν.withDensity D from hmap]
      exact integral_withDensity_eq_integral_toReal_smul hD hDfin _
    _ = _ := integral_congr_ae he

private theorem pairing_components (g : RiemannianMetric S) (c : TangentIndex S)
    (p : M) (hp : p ∈ c.val.source) (V : TangentSpace S p) (X : Field S) :
    pairing g p V (X.val p) =
      ∑ i : Fin n, pairing g p V (coordinateVector c i p) * component c X i p := by
  classical
  let e := (tangentStructure S).fiberCoordinates.equiv c.val c.property p hp
  have hX : X.val p = ∑ i : Fin n, component c X i p • coordinateVector c i p := by
    apply e.injective
    rw [map_sum]
    have hev (i : Fin n) : e (coordinateVector c i p) = Pi.single i 1 := by
      rw [← coordinateVector_eq c p hp]
      exact e.apply_symm_apply _
    simp_rw [map_smul, hev]
    ext j
    simp [Pi.single_apply]
    exact (component_coordinates c p hp X j).symm
  nth_rw 1 [hX]
  simp only [map_sum, map_smul, smul_eq_mul]
  exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)

private theorem integrate_chart_field (g : RiemannianMetric S)
    (C : Connection (tangentBundle S)) (hC : IsLeviCivita g C)
    (U : Opens M) (f : M → ℝ) (G : (p : M) → TangentSpace S p)
    (hG : isWeakGradient g U f G) (X : Field S) (c : TangentIndex S)
    (hK : IsCompact (sectionSupport X.val))
    (hc : sectionSupport X.val ⊆ (chart c).source)
    (hU : sectionSupport X.val ⊆ U) :
    letI : MeasurableSpace M := borel M
    IntegrableOn (fun p => pairing g p (G p) (X.val p)) U (P202.CutNullData.volume g) ∧
    IntegrableOn (fun p => f p * divergence C X p) U (P202.CutNullData.volume g) ∧
    -(∫ p in (U : Set M), pairing g p (G p) (X.val p) ∂P202.CutNullData.volume g) =
      ∫ p in (U : Set M), f p * divergence C X p ∂P202.CutNullData.volume g := by
  classical
  letI : MeasurableSpace M := borel M
  letI : BorelSpace M := ⟨rfl⟩
  let Ω := chartDomain c U
  let q := (chart c).symm
  let μ := P202.CutNullData.volume g
  let ν : Measure (P201Specs.Space n) := volume.restrict Ω
  obtain ⟨hf, hweak⟩ := hG c
  choose ψ hψ hψ' using weighted_component_test g X U c hK hc hU
  let A (i : Fin n) (x : P201Specs.Space n) :=
    pairing g (q x) (G (q x)) (coordinateVector c i (q x)) * ψ i x
  let B (i : Fin n) (x : P201Specs.Space n) :=
    f (q x) * fderiv ℝ (ψ i) x (P201Specs.coordinate n i)
  have htest (i : Fin n) : Integrable (A i) ν ∧ Integrable (B i) ν ∧
      -(∫ x, A i x ∂ν) = ∫ x, B i x ∂ν :=
    integrate_weak_partial hf (hweak i).2.1 i (hweak i).2.2 (ψ i)
  have hsum :
      Integrable (fun x => ∑ i, A i x) ν ∧ Integrable (fun x => ∑ i, B i x) ν ∧
      -(∫ x, ∑ i, A i x ∂ν) = ∫ x, ∑ i, B i x ∂ν := by
    refine ⟨integrable_finsetSum _ (fun i _ => (htest i).1),
      integrable_finsetSum _ (fun i _ => (htest i).2.1), ?_⟩
    rw [integral_finsetSum _ (fun i _ => (htest i).1),
      integral_finsetSum _ (fun i _ => (htest i).2.1), ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => (htest i).2.2
  have aeΩ := ae_restrict_mem Ω.isOpen.measurableSet (μ := (volume : Measure (P201Specs.Space n)))
  have hA : (fun x => ∑ i, A i x) =ᵐ[ν]
      fun x => chartDensity g c x * pairing g (q x) (G (q x)) (X.val (q x)) := by
    filter_upwards [aeΩ] with x hx
    have hp : q x ∈ (chart c).source := (chart c).map_target hx.1
    have hr := (chart c).right_inv hx.1
    change (∑ i, A i x) = rho g c (q x) * pairing g (q x) (G (q x)) (X.val (q x))
    rw [pairing_components g c (q x) hp, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    have hval := hψ i (q x) hp
    rw [hr] at hval
    dsimp only [A]
    rw [hval]
    ring
  have hB : (fun x => ∑ i, B i x) =ᵐ[ν]
      fun x => chartDensity g c x * (f (q x) * divergence C X (q x)) := by
    filter_upwards [aeΩ] with x hx
    have hp : q x ∈ (chart c).source := (chart c).map_target hx.1
    have hp' : q x ∈ (tangentBundle S).baseSet c := by
      rw [(tangentRealization S).baseSet c]
      exact hp
    have hr := (chart c).right_inv hx.1
    change (∑ i, B i x) = rho g c (q x) * (f (q x) * divergence C X (q x))
    rw [P202.Geometry.ScalarCalculus.divergence_coordinates g C hC X c ⟨q x, hp'⟩]
    have hρ := (P202.Geometry.ScalarCalculus.rho_positive g c ⟨q x, hp'⟩).ne'
    calc
      (∑ i, B i x) = f (q x) * ∑ i : Fin n,
          coordinateDerivative c i (fun p => rho g c p * component c X i p) (q x) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        have hd := hψ' i (q x) hp
        rw [hr] at hd
        exact congrArg (f (q x) * ·) hd
      _ = _ := by dsimp only; field_simp
  obtain ⟨hAi, hAeq⟩ := transport_chart_integral g c U
    (fun p => pairing g p (G p) (X.val p)) (hsum.1.congr hA)
  obtain ⟨hBi, hBeq⟩ := transport_chart_integral g c U
    (fun p => f p * divergence C X p) (hsum.2.1.congr hB)
  have hsub : (chart c).source ∩ (U : Set M) ⊆ U := inter_subset_right
  have ha0 (p : M) (hp : p ∈ (U : Set M) \ ((chart c).source ∩ (U : Set M))) :
      pairing g p (G p) (X.val p) = 0 := by
    have hz : X.val p = 0 := by
      by_contra hn
      exact hp.2 ⟨hc (subset_closure hn), hp.1⟩
    rw [hz, map_zero]
  have hb0 (p : M) (hp : p ∈ (U : Set M) \ ((chart c).source ∩ (U : Set M))) :
      f p * divergence C X p = 0 := by
    have hz : divergence C X p = 0 := by
      by_contra hn
      exact hp.2 ⟨hc (divergence_support C X (subset_closure hn)), hp.1⟩
    rw [hz, mul_zero]
  refine ⟨hAi.of_ae_sdiff_eq_zero U.isOpen.measurableSet.nullMeasurableSet
    (Eventually.of_forall ha0), hBi.of_ae_sdiff_eq_zero U.isOpen.measurableSet.nullMeasurableSet
    (Eventually.of_forall hb0), ?_⟩
  change -(∫ p in (U : Set M), pairing g p (G p) (X.val p) ∂μ) =
    ∫ p in (U : Set M), f p * divergence C X p ∂μ
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero U.isOpen.measurableSet hsub ha0,
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero U.isOpen.measurableSet hsub hb0,
    hAeq, hBeq, ← integral_congr_ae hA, ← integral_congr_ae hB]
  exact hsum.2.2

theorem integration_by_parts_conditional : integration_by_partsType.{u} := by
  classical
  intro n M _ S _ g C U f G hC _ _ hG φ hφ
  letI : MeasurableSpace M := borel M
  letI : BorelSpace M := ⟨rfl⟩
  let X := gradient g φ
  have hXU : sectionSupport X.val ⊆ U := (gradient_support_subset g φ).trans hφ.2
  have hX : IsCompact (sectionSupport X.val) :=
    hφ.1.of_isClosed_subset isClosed_closure (gradient_support_subset g φ)
  obtain ⟨ρ, hρ, hsub⟩ := SmoothManifolds.exists_smooth_partition S
    (fun c : TangentIndex S => (chart c).source) (fun _ => (chart _).open_source)
    (by
      intro p
      obtain ⟨c, hac, hp⟩ := S.smoothStructure.property.1.1 p
      exact ⟨⟨c, hac⟩, hp⟩)
  let w (i : TangentIndex S) : GlobalSmooth S :=
    ⟨ρ i, (SmoothManifolds.mem_globalSmoothAlgebra_iff S (ρ i)).mpr (hρ.1 i)⟩
  let Y (i : TangentIndex S) := mulSection (w i) X
  obtain ⟨s, _, hsum, hdiv⟩ := finite_field_partition C X hX w hρ.2.2.1 hρ.2.2.2
  let ν := (P202.CutNullData.volume g).restrict U
  have hpart (i : TangentIndex S) :
      Integrable (fun p => pairing g p (G p) ((Y i).val p)) ν ∧
      Integrable (fun p => f p * divergence C (Y i) p) ν ∧
      -(∫ p, pairing g p (G p) ((Y i).val p) ∂ν) =
        ∫ p, f p * divergence C (Y i) p ∂ν :=
    integrate_chart_field g C hC U f G hG (Y i) i
      (hX.of_isClosed_subset isClosed_closure ((mulSection_support (w i) X).trans inter_subset_right))
      ((mulSection_support (w i) X).trans (inter_subset_left.trans (hsub i)))
      ((mulSection_support (w i) X).trans (inter_subset_right.trans hXU))
  have hpair : testPairing g G φ = fun p => ∑ i ∈ s, pairing g p (G p) ((Y i).val p) := by
    funext p
    change pairing g p (G p) (X.val p) = _
    have he := congrArg (fun F : Field S => F.val p) hsum
    simp only [Submodule.coe_sum, Finset.sum_apply] at he
    rw [he, map_sum]
  have hlap : (fun p => f p * laplacian g C φ p) =
      fun p => ∑ i ∈ s, f p * divergence C (Y i) p := by
    funext p
    change f p * divergence C X p = _
    rw [hdiv, Finset.mul_sum]
  rw [hpair, hlap]
  refine ⟨integrable_finsetSum _ (fun i _ => (hpart i).1),
    integrable_finsetSum _ (fun i _ => (hpart i).2.1), ?_⟩
  change -(∫ p, ∑ i ∈ s, pairing g p (G p) ((Y i).val p) ∂ν) =
    ∫ p, ∑ i ∈ s, f p * divergence C (Y i) p ∂ν
  rw [integral_finsetSum _ (fun i _ => (hpart i).1),
    integral_finsetSum _ (fun i _ => (hpart i).2.1), ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => (hpart i).2.2

theorem le_iff_test_laplacian_conditional
    (existsGradient : WeakGradientFieldSpec.exists_weak_gradientType.{u}) :
    le_iff_test_laplacianType.{u} := by
  intro n M _ S _ g C U f h hC hn hf
  constructor
  · rintro ⟨hh, G, hG, htests⟩
    refine ⟨hh, fun φ hφ hφ₀ => ?_⟩
    obtain ⟨_, hi, he⟩ := integration_by_parts_conditional g C U f G hC hn hf hG φ hφ
    obtain ⟨_, hhφ, hle⟩ := htests φ hφ hφ₀
    exact ⟨hi, hhφ, he ▸ hle⟩
  · rintro ⟨hh, htests⟩
    obtain ⟨G, hG, _⟩ := existsGradient g U f hn hf
    refine ⟨hh, G, hG, fun φ hφ hφ₀ => ?_⟩
    obtain ⟨hi, _, he⟩ := integration_by_parts_conditional g C U f G hC hn hf hG φ hφ
    obtain ⟨_, hhφ, hle⟩ := htests φ hφ hφ₀
    exact ⟨hi, hhφ, he.symm ▸ hle⟩

theorem eq_iff_test_laplacian_conditional
    (existsGradient : WeakGradientFieldSpec.exists_weak_gradientType.{u}) :
    eq_iff_test_laplacianType.{u} := by
  intro n M _ S _ g C U f h hC hn hf
  constructor
  · rintro ⟨hh, G, hG, htests⟩
    refine ⟨hh, fun φ hφ => ?_⟩
    obtain ⟨_, hi, he⟩ := integration_by_parts_conditional g C U f G hC hn hf hG φ hφ
    obtain ⟨_, hhφ, hEq⟩ := htests φ hφ
    exact ⟨hi, hhφ, he.symm.trans hEq⟩
  · rintro ⟨hh, htests⟩
    obtain ⟨G, hG, _⟩ := existsGradient g U f hn hf
    refine ⟨hh, G, hG, fun φ hφ => ?_⟩
    obtain ⟨hi, _, he⟩ := integration_by_parts_conditional g C U f G hC hn hf hG φ hφ
    obtain ⟨_, hhφ, hEq⟩ := htests φ hφ
    exact ⟨hi, hhφ, he.trans hEq⟩

end VectorTests

section OpposingInequalities

open SmoothManifolds.ModelData
open P202.Geometry.GreenDivergenceCore

variable {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}

private theorem gradient_add (g : RiemannianMetric S) (φ ψ : GlobalSmooth S) :
    gradient g (φ + ψ) = gradient g φ + gradient g ψ := by
  apply Subtype.ext
  funext p
  change (gradient g (φ + ψ)).val p = (gradient g φ).val p + (gradient g ψ).val p
  apply (musical g p).injective
  apply LinearMap.ext
  intro v
  simp only [map_add, LinearMap.add_apply]
  simp only [P202.Geometry.ScalarCalculus.musical_apply,
    P202.Geometry.ScalarCalculus.gradient_pairing]
  have hs (χ : GlobalSmooth S) :
      (scalarGerm S χ.val p).val = Filter.Germ.ofFun χ.val :=
    P202.Geometry.ScalarCalculus.scalarGerm_val
      ((SmoothManifolds.scalarContDiffAt_iff _ _ _ _).mp
        ((SmoothManifolds.mem_globalSmoothAlgebra_iff S χ.val).mp χ.property p))
  have he : scalarGerm S (φ + ψ).val p =
      scalarGerm S φ.val p + scalarGerm S ψ.val p := by
    apply Subtype.ext
    rw [hs, show (scalarGerm S φ.val p + scalarGerm S ψ.val p).val =
      (scalarGerm S φ.val p).val + (scalarGerm S ψ.val p).val from rfl, hs, hs]
    rfl
  change v.val (scalarGerm S (φ + ψ).val p) =
    v.val (scalarGerm S φ.val p) + v.val (scalarGerm S ψ.val p)
  rw [he, map_add]

private theorem laplacian_add (g : RiemannianMetric S) (C : Connection (tangentBundle S))
    (φ ψ : GlobalSmooth S) (p : M) :
    laplacian g C (φ + ψ) p = laplacian g C φ p + laplacian g C ψ p := by
  unfold laplacian
  rw [gradient_add, divergence_add]

private theorem nonnegative_tests_add (U : Opens M) (φ : GlobalSmooth S) (hφ : isTest U φ) :
    ∃ ψ : GlobalSmooth S, isTest U ψ ∧ isTest U (φ + ψ) ∧
      (∀ p, 0 ≤ ψ.val p) ∧ ∀ p, 0 ≤ (φ + ψ).val p := by
  letI : T2Space M := S.topologicalManifold.hausdorff
  obtain ⟨χ, hχ, hχc⟩ := SmoothManifolds.exists_compactly_supported_smooth_cutoff
    S (tsupport φ.val) U hφ.1 U.isOpen hφ.2
  let χs : GlobalSmooth S := ⟨χ, (SmoothManifolds.mem_globalSmoothAlgebra_iff S χ).mpr hχ.1⟩
  have hcont : Continuous (-φ.val) := by
    apply Continuous.neg
    exact continuous_iff_continuousAt.mpr fun p =>
      ((SmoothManifolds.scalarContDiffAt_iff _ _ _ _).mp
        ((SmoothManifolds.mem_globalSmoothAlgebra_iff S φ.val).mp φ.property p)).1
  obtain ⟨a, ha⟩ := hφ.1.bddAbove_image hcont.continuousOn
  let b := max 0 a
  let ψ : GlobalSmooth S := b • χs
  have hψsupp : tsupport ψ.val ⊆ tsupport χ := tsupport_smul_subset_right (fun _ => b) χ
  have hψ : isTest U ψ :=
    ⟨hχc.of_isClosed_subset isClosed_closure hψsupp, hψsupp.trans hχ.2.2.2⟩
  have hsum : isTest U (φ + ψ) :=
    ⟨hφ.1.add hψ.1, (tsupport_add φ.val ψ.val).trans (union_subset hφ.2 hψ.2)⟩
  have hnonneg (p : M) : 0 ≤ ψ.val p :=
    mul_nonneg (le_max_left 0 a) (hχ.2.1 p).1
  refine ⟨ψ, hψ, hsum, hnonneg, fun p => ?_⟩
  change 0 ≤ φ.val p + ψ.val p
  by_cases hp : p ∈ tsupport φ.val
  · obtain ⟨V, _, hV, heq⟩ := hχ.2.2.1
    have hpχ : χ p = 1 := heq (hV hp)
    have hbound : -φ.val p ≤ b := (ha (mem_image_of_mem (-φ.val) hp)).trans (le_max_right 0 a)
    change 0 ≤ φ.val p + b * χ p
    rw [hpχ, mul_one]
    linarith
  · have hz : φ.val p = 0 := by
      by_contra hn
      exact hp (subset_closure hn)
    simpa only [hz, zero_add] using hnonneg p

theorem eq_of_opposing_inequalities_conditional
    (existsGradient : WeakGradientFieldSpec.exists_weak_gradientType.{u}) :
    eq_of_opposing_inequalitiesType.{u} := by
  intro n M _ S _ g U f h hn hf hle hge
  letI : MeasurableSpace M := borel M
  let μ := (P202.CutNullData.volume g).restrict U
  obtain ⟨C, hC⟩ := (Geo0701.C0109.scalar_calculus.2.2.2.2.2.2.2.2 g).1
  have hfneg : locallyLipschitz g U (-f) := by
    intro p hp
    obtain ⟨V, hpV, hVU, K, hK⟩ := hf p hp
    refine ⟨V, hpV, hVU, K, fun x hx y hy => ?_⟩
    simpa only [Pi.neg_apply, neg_sub_neg, abs_sub_comm] using hK x hx y hy
  obtain ⟨hh, hle'⟩ := (le_iff_test_laplacian_conditional existsGradient g C U f h hC hn hf).mp hle
  obtain ⟨_, hge'⟩ :=
    (le_iff_test_laplacian_conditional existsGradient g C U (-f) (-h) hC hn hfneg).mp hge
  let L (φ : GlobalSmooth S) := fun p => f p * laplacian g C φ p
  let R (φ : GlobalSmooth S) := fun p => h p * φ.val p
  have hnonneg (φ : GlobalSmooth S) (hφ : isTest U φ) (hφ₀ : ∀ p ∈ U, 0 ≤ φ.val p) :
      Integrable (L φ) μ ∧ Integrable (R φ) μ ∧ (∫ p, L φ p ∂μ) = ∫ p, R φ p ∂μ := by
    obtain ⟨hL, hR, h₁⟩ := hle' φ hφ hφ₀
    obtain ⟨_, _, h₂⟩ := hge' φ hφ hφ₀
    refine ⟨hL, hR, le_antisymm h₁ ?_⟩
    change (∫ p, (-f p) * laplacian g C φ p ∂μ) ≤ (∫ p, (-h p) * φ.val p ∂μ) at h₂
    simp only [neg_mul, integral_neg] at h₂
    exact neg_le_neg_iff.mp h₂
  apply (eq_iff_test_laplacian_conditional existsGradient g C U f h hC hn hf).mpr
  refine ⟨hh, fun φ hφ => ?_⟩
  obtain ⟨ψ, hψ, hsum, hψ₀, hsum₀⟩ := nonnegative_tests_add U φ hφ
  obtain ⟨hLψ, hRψ, hψeq⟩ := hnonneg ψ hψ (fun p _ => hψ₀ p)
  obtain ⟨hLsum, hRsum, hsumeq⟩ := hnonneg (φ + ψ) hsum (fun p _ => hsum₀ p)
  have hL : L φ = L (φ + ψ) - L ψ := by
    funext p
    simp only [L, Pi.sub_apply, laplacian_add, mul_add, add_sub_cancel_right]
  have hR : R φ = R (φ + ψ) - R ψ := by
    funext p
    change h p * φ.val p = h p * (φ.val p + ψ.val p) - h p * ψ.val p
    rw [mul_add, add_sub_cancel_right]
  change Integrable (L φ) μ ∧ Integrable (R φ) μ ∧ (∫ p, L φ p ∂μ) = ∫ p, R φ p ∂μ
  rw [hL, hR]
  exact ⟨hLsum.sub hLψ, hRsum.sub hRψ, by
    simp only [Pi.sub_apply]
    rw [integral_sub hLsum hLψ, integral_sub hRsum hRψ, hsumeq, hψeq]⟩

end OpposingInequalities

end Geo0701.WeakGradient

universe v8_closure_16c84378ecedd88d_u0
theorem _root_.«Geo0701».«WeakGradient».«constants» : _root_.«Geo0701».«WeakGradientSpec».«constantsType».{v8_closure_16c84378ecedd88d_u0} :=
  @_root_.«Geo0701».«WeakGradient».«constants_conditional».{v8_closure_16c84378ecedd88d_u0}
theorem _root_.«Geo0701».«WeakGradient».«eq_iff_test_laplacian» : _root_.«Geo0701».«WeakGradientSpec».«eq_iff_test_laplacianType».{v8_closure_16c84378ecedd88d_u0} :=
  @_root_.«Geo0701».«WeakGradient».«eq_iff_test_laplacian_conditional».{v8_closure_16c84378ecedd88d_u0} (@_root_.«Geo0701».«WeakGradientField».«exists_weak_gradient».{v8_closure_16c84378ecedd88d_u0})
theorem _root_.«Geo0701».«WeakGradient».«eq_of_opposing_inequalities» : _root_.«Geo0701».«WeakGradientSpec».«eq_of_opposing_inequalitiesType».{v8_closure_16c84378ecedd88d_u0} :=
  @_root_.«Geo0701».«WeakGradient».«eq_of_opposing_inequalities_conditional».{v8_closure_16c84378ecedd88d_u0} (@_root_.«Geo0701».«WeakGradientField».«exists_weak_gradient».{v8_closure_16c84378ecedd88d_u0})
theorem _root_.«Geo0701».«WeakGradient».«gradient_restrict» : _root_.«Geo0701».«WeakGradientSpec».«gradient_restrictType».{v8_closure_16c84378ecedd88d_u0} :=
  @_root_.«Geo0701».«WeakGradient».«gradient_restrict_conditional».{v8_closure_16c84378ecedd88d_u0}
theorem _root_.«Geo0701».«WeakGradient».«integration_by_parts» : _root_.«Geo0701».«WeakGradientSpec».«integration_by_partsType».{v8_closure_16c84378ecedd88d_u0} :=
  @_root_.«Geo0701».«WeakGradient».«integration_by_parts_conditional».{v8_closure_16c84378ecedd88d_u0}
theorem _root_.«Geo0701».«WeakGradient».«laplacian_restrict» : _root_.«Geo0701».«WeakGradientSpec».«laplacian_restrictType».{v8_closure_16c84378ecedd88d_u0} :=
  @_root_.«Geo0701».«WeakGradient».«laplacian_restrict_conditional».{v8_closure_16c84378ecedd88d_u0}
theorem _root_.«Geo0701».«WeakGradient».«le_iff_test_laplacian» : _root_.«Geo0701».«WeakGradientSpec».«le_iff_test_laplacianType».{v8_closure_16c84378ecedd88d_u0} :=
  @_root_.«Geo0701».«WeakGradient».«le_iff_test_laplacian_conditional».{v8_closure_16c84378ecedd88d_u0} (@_root_.«Geo0701».«WeakGradientField».«exists_weak_gradient».{v8_closure_16c84378ecedd88d_u0})
