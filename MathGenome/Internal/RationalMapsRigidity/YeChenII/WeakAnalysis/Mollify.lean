import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.WeakAnalysis.Mollify
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import MathGenome.Internal.FourierSobolev.P102.U2.ApproximateIdentities

open Filter MeasureTheory Set Function Metric TopologicalSpace ContinuousLinearMap
open scoped ContDiff ENNReal Topology Convolution

noncomputable section

namespace YeChenII.Mollify

open MollifySpec (radius rawKernel kernel smooth localized SmallRadii iterPartial)
open DiskSpec (planeArea)
open QcSpec (PlaneTest planePartial planeTestPairing)

local instance : planeArea.IsAddHaarMeasure := inferInstanceAs (volume : Measure ℂ).IsAddHaarMeasure

private theorem raw_nonneg (r : radius) (z : ℂ) : 0 ≤ rawKernel r z :=
  Real.smoothTransition.nonneg _

private theorem raw_smooth (r : radius) : ContDiff ℝ ∞ (rawKernel r) := by
  have h : ContDiff ℝ ∞ Complex.normSq := by
    change ContDiff ℝ ∞ (fun z : ℂ => z.re * z.re + z.im * z.im)
    have hr := Complex.reCLM.contDiff (n := ∞)
    have hi := Complex.imCLM.contDiff (n := ∞)
    exact (hr.mul hr).add (hi.mul hi)
  exact Real.smoothTransition.contDiff.comp ((contDiff_const.sub h).div_const _)

private theorem raw_support (r : radius) : support (rawKernel r) ⊆ ball 0 r.1 := by
  intro x hx
  by_contra hn
  apply hx
  apply Real.smoothTransition.zero_of_nonpos
  apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
  rw [mem_ball, dist_zero_right, not_lt] at hn
  rw [Complex.normSq_eq_norm_sq]
  nlinarith [r.2, norm_nonneg x]

private theorem raw_compact (r : radius) : HasCompactSupport (rawKernel r) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 r.1)
    ((raw_support r).trans ball_subset_closedBall)

private theorem raw_one (r : radius) {x : ℂ} (hx : x ∈ closedBall 0 (r.1 / 2)) :
    rawKernel r x = 1 := by
  apply Real.smoothTransition.one_of_one_le
  have hr : 0 < r.1 ^ 2 / 2 := div_pos (pow_pos r.2 _) (by norm_num)
  rw [le_div_iff₀ hr, one_mul, Complex.normSq_eq_norm_sq]
  rw [mem_closedBall, dist_zero_right] at hx
  nlinarith [sq_nonneg r.1, mul_nonneg (norm_nonneg x) (sub_nonneg.mpr hx)]

private theorem raw_integral_pos (r : radius) : 0 < ∫ z, rawKernel r z ∂planeArea := by
  rw [integral_pos_iff_support_of_nonneg (raw_nonneg r) ((raw_smooth r).continuous.integrable_of_hasCompactSupport (raw_compact r))]
  refine (measure_ball_pos planeArea (0 : ℂ) (half_pos r.2)).trans_le (measure_mono ?_)
  intro x hx
  show rawKernel r x ≠ 0
  rw [raw_one r (ball_subset_closedBall hx)]
  exact one_ne_zero

private theorem kernel_support (r : radius) : support (kernel r) ⊆ ball 0 r.1 := by
  intro x hx
  apply raw_support r
  contrapose hx
  simp [notMem_support.mp hx, kernel]

theorem kernel_properties : MollifySpec.kernel_properties := by
  intro r
  refine ⟨(raw_smooth r).div_const _, fun z => div_nonneg (raw_nonneg r z) (raw_integral_pos r).le,
    fun z w h => ?_, closure_minimal ((kernel_support r).trans ball_subset_closedBall) isClosed_closedBall, ?_⟩
  · simp [kernel, rawKernel, Complex.normSq_eq_norm_sq, h]
  · unfold kernel
    rw [integral_div, div_self (raw_integral_pos r).ne']

theorem exists_cutoff : MollifySpec.exists_cutoff := by
  intro K U hK hU hKU
  obtain ⟨L, hL, hLc, hKL, hLU⟩ := exists_compact_closed_between hK hU hKU
  obtain ⟨V, hV, hLV, hVU, hVc⟩ :=
    exists_open_between_and_isCompact_closure hL hU hLU
  obtain ⟨χ, hχ, hχ01, hχsupp, hχone⟩ := exists_contDiff_support_eq_eq_one_iff hV hLc hLV
  have hsupport : tsupport χ = closure V := congrArg closure hχsupp
  exact ⟨χ, hχ, by simpa only [HasCompactSupport, hsupport] using hVc,
    hsupport ▸ hVU, fun x => hχ01 (mem_range_self x),
    interior L, isOpen_interior, hKL, fun x hx => (hχone x).1 (interior_subset hx)⟩

theorem translation_tendsto : MollifySpec.translation_tendsto := by
  intro 𝕜 _ p hp hpt u hu
  let : Fact (1 ≤ p) := ⟨hp⟩
  exact P102.U2.ApproximateIdentities.translation_norm_tendsto planeArea hpt.ne hu

private theorem smooth_eq_convolution {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (r : radius) (u : ℂ → E) :
    smooth r u = kernel r ⋆[lsmul ℝ ℝ, planeArea] u := by
  funext z
  rw [convolution_lsmul_swap]
  rfl

private theorem kernel_compact (r : radius) : HasCompactSupport (kernel r) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 r.1)
    ((kernel_support r).trans ball_subset_closedBall)

private theorem kernel_smooth (r : radius) : ContDiff ℝ ∞ (kernel r) :=
  (kernel_properties r).1

private theorem smooth_global {𝕜 : Type} [RCLike 𝕜] {v : ℂ → 𝕜}
    (hv : LocallyIntegrable v planeArea) (r : radius) :
    ContDiff ℝ ∞ (smooth r v) := by
  rw [smooth_eq_convolution]
  exact (kernel_compact r).contDiff_convolution_left (lsmul ℝ ℝ) (kernel_smooth r) hv

private theorem smooth_locality {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : radius} {u v : ℂ → E} {z : ℂ}
    (h : EqOn u v (closedBall z r.1)) : smooth r u z = smooth r v z := by
  apply integral_congr_ae
  filter_upwards with w
  by_cases hw : w ∈ closedBall z r.1
  · rw [h hw]
  · have hk : kernel r (z-w) = 0 := by
      by_contra hn
      have := (kernel_properties r).2.2.2.1 (subset_tsupport _ hn)
      exact hw (by simpa only [mem_closedBall, dist_zero_right, dist_eq_norm, sub_zero, norm_sub_rev] using this)
    simp [hk]

private theorem local_agreement {𝕜 : Type} [RCLike 𝕜] {U : Set ℂ} {u : ℂ → 𝕜}
    {r : radius} {z : ℂ} (hz : z ∈ MollifySpec.interior U r) :
    ∃ K : Set ℂ, IsCompact K ∧ K ⊆ U ∧
      localized U r u =ᶠ[𝓝 z] smooth r (K.indicator u) := by
  obtain ⟨s, hrs, hK⟩ := hz
  refine ⟨closedBall z s, isCompact_closedBall _ _, hK, ?_⟩
  filter_upwards [ball_mem_nhds z (sub_pos.mpr hrs)] with x hx
  apply smooth_locality
  intro w hw
  have hwK : w ∈ closedBall z s := by
    simp only [mem_closedBall, mem_ball] at hw hx ⊢
    linarith [dist_triangle w x z]
  simp [hK hwK, hwK]

theorem smooth_locally_integrable : MollifySpec.smooth_locally_integrable := by
  intro 𝕜 _ U u hU hu r z hz
  obtain ⟨K, hK, hKU, hEq⟩ := local_agreement (u := u) hz
  have hi : Integrable (K.indicator u) planeArea :=
    (integrable_indicator_iff hK.measurableSet).2 (hu.integrableOn_compact_subset hKU hK)
  exact ((smooth_global hi.locallyIntegrable r).contDiffAt.congr_of_eventuallyEq hEq).contDiffWithinAt

private theorem pairing_eq_global {𝕜 : Type} [RCLike 𝕜]
    {U : Set ℂ} {u φ : ℂ → 𝕜} (hU : MeasurableSet U) (hφ : support φ ⊆ U) :
    planeTestPairing U u φ = ∫ x, u x * φ x ∂planeArea := by
  change (∫ x in U, u x * φ x ∂planeArea) = _
  rw [← integral_indicator hU]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ U
  · simp [hx]
  · have hzero : φ x = 0 := notMem_support.mp (fun he => hx (hφ he))
    simp [hx, hzero]

theorem ae_eq_of_tests : MollifySpec.ae_eq_of_tests := by
  intro 𝕜 _ U u v hU hu hv h
  have hz := hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero (hu.sub hv) (by
    intro g hg hgc hgs
    let φ : ℂ → 𝕜 := fun x => algebraMap ℝ 𝕜 (g x)
    have hφsupp : tsupport φ ⊆ tsupport g :=
      closure_mono (fun x hx hxzero => hx (by simp [φ, hxzero]))
    let T : PlaneTest (⊤ : Opens ℂ) 𝕜 :=
      ⟨φ, (algebraMapCLM ℝ 𝕜).contDiff.comp hg, hgc.of_isClosed_subset (isClosed_tsupport _) hφsupp,
        subset_univ _⟩
    have hp : support φ ⊆ U := (subset_tsupport φ).trans (hφsupp.trans hgs)
    have heq := h T (hφsupp.trans hgs)
    change planeTestPairing U u φ = planeTestPairing U v φ at heq
    rw [pairing_eq_global hU.measurableSet hp, pairing_eq_global hU.measurableSet hp] at heq
    have hint (f : ℂ → 𝕜) (hf : LocallyIntegrableOn f U planeArea) :
        Integrable (fun x => f x * φ x) planeArea := by
      have hl : LocallyIntegrableOn (fun x => g x • f x) U planeArea :=
        hf.continuousOn_smul hU.isLocallyClosed hg.continuous.continuousOn
      have hi : Integrable (fun x => g x • f x) planeArea := by
        have hS : IsCompact (tsupport g) := hgc
        convert (integrable_indicator_iff hS.measurableSet).2
          (hl.integrableOn_compact_subset hgs hS) using 1
        ext x
        by_cases hx : x ∈ tsupport g
        · simp [hx]
        · have hz : g x = 0 := notMem_support.mp (fun hm => hx (subset_tsupport _ hm))
          simp [hx, hz]
      simpa only [Algebra.smul_def, mul_comm _ (f _), φ] using hi
    simp_rw [Pi.sub_apply, Algebra.smul_def, mul_sub, mul_comm (algebraMap ℝ 𝕜 (g _)),
      show ∀ x, algebraMap ℝ 𝕜 (g x) = φ x from fun _ => rfl]
    rw [integral_sub (hint u hu) (hint v hv), heq, sub_self])
  filter_upwards [(ae_restrict_iff' hU.measurableSet).2 hz] with x hx
  exact sub_eq_zero.mp hx


private theorem radius_tendsto : Tendsto (Subtype.val : radius → ℝ) SmallRadii (𝓝 0) :=
  tendsto_comap

private theorem radius_tendsto_pos : Tendsto (Subtype.val : radius → ℝ) SmallRadii (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.2 ⟨radius_tendsto, Eventually.of_forall fun r : radius => r.2⟩

private theorem eventually_small {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ r : radius in SmallRadii, r.1 < δ :=
  radius_tendsto.eventually (gt_mem_nhds hδ)

private theorem kernelLp {𝕜 : Type} [RCLike 𝕜] {p : ℝ≥0∞} (hp : 1 ≤ p) (hpt : p ≠ ⊤)
    {u : ℂ → 𝕜} (hu : MemLp u p planeArea) :
    Tendsto (fun r => eLpNorm (smooth r u - u) p planeArea) SmallRadii (𝓝 0) := by
  let k (t : ℝ) (z : ℂ) : 𝕜 := if h : 0 < t then algebraMap ℝ 𝕜 (kernel ⟨t,h⟩ z) else 0
  have hk (r : radius) (z : ℂ) : k r.1 z = algebraMap ℝ 𝕜 (kernel r z) := dite_eq_left r.2
  have hnorm (r : radius) : (fun z => ‖k r.1 z‖) = kernel r := by
    funext z
    rw [hk, norm_algebraMap', Real.norm_of_nonneg ((kernel_properties r).2.1 z)]
  have hcond : P102.U2.ApproximateIdentitiesExpected.Conditions planeArea k := by
    refine ⟨?_, ?_, ⟨1, zero_le_one, ?_⟩, ?_⟩
    · intro t ht
      exact Integrable.congr ((algebraMapCLM ℝ 𝕜).integrable_comp
        ((kernel_smooth ⟨t,ht⟩).continuous.integrable_of_hasCompactSupport (kernel_compact ⟨t,ht⟩)))
        (Eventually.of_forall fun z => (hk ⟨t,ht⟩ z).symm)
    · intro t ht
      simp_rw [hk ⟨t,ht⟩]
      change (∫ z, (algebraMapCLM ℝ 𝕜) (kernel ⟨t,ht⟩ z) ∂planeArea) = _
      rw [ContinuousLinearMap.integral_comp_comm _ ((kernel_smooth ⟨t,ht⟩).continuous.integrable_of_hasCompactSupport
        (kernel_compact ⟨t,ht⟩)), (kernel_properties ⟨t,ht⟩).2.2.2.2]
      exact map_one (algebraMap ℝ 𝕜)
    · intro t ht
      rw [hnorm ⟨t,ht⟩, (kernel_properties ⟨t,ht⟩).2.2.2.2]
    · intro δ hδ
      apply tendsto_const_nhds.congr'
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (gt_mem_nhds hδ)] with t ht htδ
      have ht' : 0 < t := ht
      rw [hnorm ⟨t,ht'⟩]
      symm
      apply setIntegral_eq_zero_of_forall_eq_zero
      intro y hy
      apply notMem_support.mp
      intro h
      exact (not_lt_of_ge (le_of_lt (show δ < dist y 0 from hy)))
        ((show dist y 0 < t from kernel_support ⟨t,ht'⟩ h).trans htδ)
  have h := (P102.U2.ApproximateIdentities.lp_recovery planeArea k hcond p hp hpt u hu).2
  apply (h.comp radius_tendsto_pos).congr
  intro r
  simp only [Function.comp_apply, hk, ← Algebra.smul_def]
  rfl

private theorem compact_margin {K U : Set ℂ} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ δ > 0, IsCompact (cthickening δ K) ∧ cthickening δ K ⊆ U := by
  obtain ⟨δ, hδ, hδU⟩ := hK.exists_cthickening_subset_open hU hKU
  exact ⟨δ, hδ, hK.cthickening, hδU⟩

theorem smooth_after_cutoff : MollifySpec.smooth_after_cutoff := by
  intro 𝕜 _ U K u hU hu hK hKU
  obtain ⟨χ, hχ, hχc, hχU, hχ01, V, hV, hKV, hχV⟩ := exists_cutoff hK hU hKU
  let C := tsupport χ
  have hC : IsCompact C := hχc
  have hCu : Integrable (C.indicator u) planeArea :=
    (integrable_indicator_iff hC.measurableSet).2 (hu.integrableOn_compact_subset hχU hC)
  have hprod : MollifySpec.cutoff χ u = fun x => χ x • C.indicator u x := by
    funext x
    by_cases hx : x ∈ C
    · rw [indicator_of_mem hx]
      rfl
    · have hz : χ x = 0 := notMem_support.mp fun h => hx (subset_tsupport _ h)
      simp [MollifySpec.cutoff, hz]
  have hi : Integrable (MollifySpec.cutoff χ u) planeArea := by
    rw [hprod]
    exact hCu.locallyIntegrable.integrable_smul_left_of_hasCompactSupport hχ.continuous hχc
  have hco : HasCompactSupport (MollifySpec.cutoff χ u) := hχc.smul_right
  refine ⟨χ, hχ, hχc, hχU, hχ01, ⟨V, hV, hKV, hχV⟩,
    fun r => ⟨smooth_global hi.locallyIntegrable r, ?_⟩, ?_⟩
  · rw [smooth_eq_convolution]
    exact (kernel_compact r).convolution (lsmul ℝ ℝ) hco
  · obtain ⟨δ, hδ, _, hCV⟩ := compact_margin hK (hV.inter hU)
      (fun x hx => ⟨hKV hx, hKU hx⟩)
    filter_upwards [eventually_small hδ] with r hr x hx
    apply smooth_locality
    intro y hy
    have h := hCV (closedBall_subset_cthickening hx δ (closedBall_subset_closedBall hr.le hy))
    have hχy : χ y = 1 := hχV h.1
    simp [MollifySpec.cutoff, hχy, h.2]

theorem tendsto_local_lp : MollifySpec.tendsto_local_lp := by
  intro 𝕜 _ p hp hpt U u hU hu K hK hKU
  obtain ⟨δ, hδ, hC, hCU⟩ := compact_margin hK hU hKU
  let C := cthickening δ K
  have hCu : MemLp (C.indicator u) p planeArea :=
    (memLp_indicator_iff_restrict hC.measurableSet.nullMeasurableSet).2 (hu C hC hCU)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (kernelLp hp hpt.ne hCu)
    (Eventually.of_forall fun _ => zero_le)
  filter_upwards [eventually_small hδ] with r hr
  have hEq : EqOn (localized U r u - u) (smooth r (C.indicator u) - C.indicator u) K := by
    intro x hx
    have hxC := self_subset_cthickening (δ := δ) K hx
    rw [Pi.sub_apply, Pi.sub_apply, indicator_of_mem hxC]
    congr 1
    apply smooth_locality
    intro y hy
    have hyC := closedBall_subset_cthickening hx δ (closedBall_subset_closedBall hr.le hy)
    rw [indicator_of_mem (hCU hyC), indicator_of_mem (show y ∈ C from hyC)]
  rw [eLpNorm_congr_ae (show (localized U r u - u) =ᵐ[planeArea.restrict K] _ from
    (ae_restrict_mem hK.measurableSet).mono hEq)]
  exact eLpNorm_mono_measure _ Measure.restrict_le_self

theorem tendsto_uniformly_on_compacts : MollifySpec.tendsto_uniformly_on_compacts := by
  intro 𝕜 _ U u hU hu K hK hKU
  obtain ⟨δ, hδ, hC, hCU⟩ := compact_margin hK hU hKU
  let C := cthickening δ K
  have hCu : ContinuousOn u C := hu.mono hCU
  have hm : AEStronglyMeasurable (U.indicator u) planeArea :=
    (aestronglyMeasurable_indicator_iff hU.measurableSet).2 (hu.aestronglyMeasurable hU.measurableSet)
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨ρ, hρ, hdist⟩ :=
    Metric.uniformContinuousOn_iff.mp (hC.uniformContinuousOn_of_continuous hCu) (ε / 2) (half_pos hε)
  filter_upwards [eventually_small (lt_min hδ hρ)] with r hr x hx
  rw [dist_comm, localized, smooth_eq_convolution]
  apply lt_of_le_of_lt _ (half_lt_self hε)
  have hxC := self_subset_cthickening (δ := δ) K hx
  rw [← indicator_of_mem (hKU hx) u]
  apply dist_convolution_le (half_pos hε).le (kernel_support r)
    (kernel_properties r).2.1 (kernel_properties r).2.2.2.2 hm
  intro y hy
  have hyδ : y ∈ closedBall x δ := ball_subset_closedBall
    (ball_subset_ball (hr.trans_le (min_le_left _ _)).le hy)
  have hyC := closedBall_subset_cthickening hx δ hyδ
  rw [indicator_of_mem (hCU hyC), indicator_of_mem (hKU hx)]
  exact (hdist y hyC x hxC ((show dist y x < r.1 from hy).trans
    (hr.trans_le (min_le_right _ _)))).le


private theorem partial_smooth {𝕜 : Type} [RCLike 𝕜] {f : ℂ → 𝕜}
    (hf : ContDiff ℝ ∞ f) (e : ℂ) : ContDiff ℝ ∞ (planePartial e f) :=
  (hf.contDiff_fderiv_apply (by simp)).comp (contDiff_id.prodMk contDiff_const)

private theorem iterPartial_smooth {𝕜 : Type} [RCLike 𝕜] {f : ℂ → 𝕜}
    (hf : ContDiff ℝ ∞ f) (es : List ℂ) : ContDiff ℝ ∞ (iterPartial es f) := by
  induction es with
  | nil => exact hf
  | cons e es ih => exact partial_smooth ih e

private theorem iterPartial_support {𝕜 : Type} [RCLike 𝕜] (f : ℂ → 𝕜)
    (es : List ℂ) : tsupport (iterPartial es f) ⊆ tsupport f := by
  induction es with
  | nil => exact Subset.rfl
  | cons e es ih => exact (tsupport_fderiv_apply_subset ℝ e).trans ih

private theorem partial_convolves {𝕜 : Type} [RCLike 𝕜] {k : ℂ → ℝ} {u : ℂ → 𝕜}
    (hc : HasCompactSupport k) (hk : ContDiff ℝ ∞ k) (hu : LocallyIntegrable u planeArea)
    (e z : ℂ) :
    planePartial e (u ⋆[(lsmul ℝ ℝ).flip, planeArea] k) z =
      ∫ w, (planePartial e k (z-w)) • u w ∂planeArea := by
  let L : 𝕜 →L[ℝ] ℝ →L[ℝ] 𝕜 := (lsmul ℝ ℝ).flip
  have hk' : ContDiff ℝ 1 k := hk.of_le (by simp)
  have h := (hc.hasFDerivAt_convolution_right L hu hk' z).fderiv
  change fderiv ℝ (u ⋆[L, planeArea] k) z e = _
  rw [h, convolution_precompR_apply L hu (hc.fderiv ℝ) (hk'.continuous_fderiv one_ne_zero)]
  rfl

private theorem iterPartial_convolves {𝕜 : Type} [RCLike 𝕜] {k : ℂ → ℝ} {u : ℂ → 𝕜}
    (hc : HasCompactSupport k) (hk : ContDiff ℝ ∞ k) (hu : LocallyIntegrable u planeArea)
    (es : List ℂ) :
    iterPartial es (u ⋆[(lsmul ℝ ℝ).flip, planeArea] k) =
      u ⋆[(lsmul ℝ ℝ).flip, planeArea] iterPartial es k := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [iterPartial, ih]
    funext z
    exact partial_convolves (hc.of_isClosed_subset (isClosed_tsupport _) (iterPartial_support k es))
      (iterPartial_smooth hk es) hu e z

private theorem iterPartial_eventuallyEq {𝕜 : Type} [RCLike 𝕜] {f g : ℂ → 𝕜} {z : ℂ}
    (h : f =ᶠ[𝓝 z] g) (es : List ℂ) :
    iterPartial es f =ᶠ[𝓝 z] iterPartial es g := by
  induction es with
  | nil => exact h
  | cons e es ih =>
    exact (ih.fderiv (𝕜 := ℝ)).mono fun x hx => congrFun (congrArg DFunLike.coe hx) e

private theorem local_iterPartial_formula {𝕜 : Type} [RCLike 𝕜]
    {U : Set ℂ} {u : ℂ → 𝕜} {r : radius} {z : ℂ}
    (hU : MeasurableSet U) (hu : LocallyIntegrableOn u U planeArea)
    (hz : z ∈ MollifySpec.interior U r) (es : List ℂ) :
    iterPartial es (localized U r u) z =
      ∫ w in U, iterPartial es (kernel r) (z-w) • u w ∂planeArea := by
  obtain ⟨s, hrs, hK⟩ := hz
  let K := closedBall z s
  have hkc : IsCompact K := isCompact_closedBall _ _
  have heq : localized U r u =ᶠ[𝓝 z] smooth r (K.indicator u) := by
    filter_upwards [ball_mem_nhds z (sub_pos.mpr hrs)] with x hx
    apply smooth_locality
    intro w hw
    have hwK : w ∈ K := by
      change dist w z ≤ s
      rw [mem_closedBall] at hw
      rw [mem_ball] at hx
      linarith [dist_triangle w x z]
    simp [hK hwK, hwK]
  have hi : Integrable (K.indicator u) planeArea :=
    (integrable_indicator_iff hkc.measurableSet).2 (hu.integrableOn_compact_subset hK hkc)
  rw [(iterPartial_eventuallyEq heq es).eq_of_nhds, smooth_eq_convolution, ← convolution_flip,
    iterPartial_convolves (kernel_compact r) (kernel_smooth r) hi.locallyIntegrable, convolution_def,
    ← integral_indicator hU]
  apply integral_congr_ae
  filter_upwards with w
  by_cases hw : w ∈ K
  · simp [hw, hK hw]
  · have hw' : iterPartial es (kernel r) (z-w) = 0 := by
      apply notMem_support.mp
      intro h
      have hv := (kernel_properties r).2.2.2.1
        (iterPartial_support _ _ (subset_tsupport _ h))
      apply hw
      simp only [mem_closedBall, dist_eq_norm, sub_zero] at hv
      exact (show dist w z ≤ r.1 by rwa [dist_eq_norm, norm_sub_rev]).trans hrs.le
    by_cases hwU : w ∈ U <;> simp [hwU, hw, hw']

private theorem partial_reflection {𝕜 : Type} [RCLike 𝕜] {f : ℂ → 𝕜}
    (hf : ContDiff ℝ ∞ f) (z e : ℂ) :
    planePartial e (fun w => f (z-w)) = fun w => -planePartial e f (z-w) := by
  funext w
  have hh := (hasFDerivAt_const (𝕜 := ℝ) z w).sub (hasFDerivAt_id w)
  have hd := (hf.differentiable (by simp) (z-w)).hasFDerivAt.comp w hh
  change fderiv ℝ (fun w => f (z-w)) w e = -fderiv ℝ f (z-w) e
  have hd' : HasFDerivAt (fun w => f (z-w)) _ w := hd
  rw [hd'.fderiv]
  simp

private theorem partial_const_mul {𝕜 : Type} [RCLike 𝕜] {f : ℂ → 𝕜} (hf : ContDiff ℝ ∞ f)
    (c : 𝕜) (e : ℂ) :
    planePartial e (fun w => c * f w) = fun w => c * planePartial e f w := by
  funext w
  have hd := (hf.differentiable (by simp) w).hasFDerivAt.const_smul c
  exact congrArg (fun d : ℂ →L[ℝ] 𝕜 => d e) hd.fderiv

private theorem iterPartial_reflection {𝕜 : Type} [RCLike 𝕜] {f : ℂ → 𝕜}
    (hf : ContDiff ℝ ∞ f) (z : ℂ) (es : List ℂ) :
    iterPartial es (fun w => f (z-w)) =
      fun w => (-1 : 𝕜)^es.length * iterPartial es f (z-w) := by
  induction es with
  | nil => simp [iterPartial]
  | cons e es ih =>
    simp only [iterPartial, List.length_cons, ih]
    have hs : ContDiff ℝ ∞ (fun w => iterPartial es f (z-w)) :=
      (iterPartial_smooth hf es).comp (contDiff_const.sub contDiff_id)
    rw [partial_const_mul hs,
      partial_reflection (iterPartial_smooth hf es)]
    funext w
    simp [pow_succ]

private theorem translate_kernel_test {𝕜 : Type} [RCLike 𝕜] {U : Set ℂ} {r : radius} {z : ℂ}
    (hz : z ∈ MollifySpec.interior U r) :
    ∃ φ : PlaneTest (⊤ : Opens ℂ) 𝕜,
      tsupport (φ : ℂ → 𝕜) ⊆ U ∧
      (φ : ℂ → 𝕜) = fun w => algebraMap ℝ 𝕜 (kernel r (z-w)) := by
  let f : ℂ → 𝕜 := fun w => algebraMap ℝ 𝕜 (kernel r (z-w))
  have hS : tsupport f ⊆ closedBall z r.1 := by
    apply closure_minimal _ isClosed_closedBall
    intro w hw
    have h : z-w ∈ support (kernel r) := by
      contrapose hw
      simp [f, notMem_support.mp hw]
    simpa only [mem_closedBall, mem_ball, dist_eq_norm, sub_zero, norm_sub_rev] using
      (show dist (z-w) 0 ≤ r.1 from (kernel_support r h).le)
  have hsm : ContDiff ℝ ∞ f :=
    (algebraMapCLM ℝ 𝕜).contDiff.comp ((kernel_smooth r).comp (contDiff_const.sub contDiff_id))
  have hco : HasCompactSupport f := (isCompact_closedBall z r.1).of_isClosed_subset (isClosed_tsupport _) hS
  obtain ⟨s, hrs, hball⟩ := hz
  exact ⟨⟨f, hsm, hco, subset_univ _⟩,
    hS.trans ((closedBall_subset_closedBall hrs.le).trans hball), rfl⟩

private theorem partial_algebraMap {𝕜 : Type} [RCLike 𝕜] {f : ℂ → ℝ}
    (hf : ContDiff ℝ ∞ f) (e : ℂ) :
    planePartial e (fun w => algebraMap ℝ 𝕜 (f w)) =
      fun w => algebraMap ℝ 𝕜 (planePartial e f w) := by
  funext w
  have h := (algebraMapCLM ℝ 𝕜).hasFDerivAt.comp w
    (hf.differentiable (by simp) w).hasFDerivAt
  exact congrArg (fun d : ℂ →L[ℝ] 𝕜 => d e) h.fderiv

theorem commute_weak_partial : MollifySpec.commute_weak_partial := by
  intro 𝕜 _ U u v e h r z hz
  obtain ⟨hU, hu, hv, hweak⟩ := h
  obtain ⟨φ, hφU, hφ⟩ := translate_kernel_test (𝕜 := 𝕜) hz
  specialize hweak φ hφU
  change iterPartial [e] (localized U r u) z = _
  rw [local_iterPartial_formula hU.measurableSet hu hz]
  change _ = ∫ w, kernel r (z-w) • U.indicator v w ∂planeArea
  have hvEq : (∫ w, kernel r (z-w) • U.indicator v w ∂planeArea) = planeTestPairing U v φ := by
    change _ = ∫ w in U, v w * φ w ∂planeArea
    rw [← integral_indicator hU.measurableSet, hφ]
    apply integral_congr_ae
    filter_upwards with w
    by_cases hw : w ∈ U <;> simp [hw, Algebra.smul_def, mul_comm]
  rw [hvEq, hweak]
  change _ = -(∫ w in U, u w * planePartial e (φ : ℂ → 𝕜) w ∂planeArea)
  have hs : ContDiff ℝ ∞ (fun w => kernel r (z-w)) :=
    (kernel_smooth r).comp (contDiff_const.sub contDiff_id)
  rw [← integral_neg, hφ, partial_algebraMap hs, partial_reflection (kernel_smooth r)]
  simp [iterPartial, Algebra.smul_def, mul_comm]

theorem tendsto_local_w12 : MollifySpec.tendsto_local_w12 := by
  intro 𝕜 _ U u dx dy h K hK hKU
  obtain ⟨hu, hx, hy, hwx, hwy⟩ := h
  obtain ⟨δ, hδ, _, hCU⟩ := compact_margin hK hwx.1 hKU
  have hT {v : ℂ → 𝕜} (hv : QcSpec.PlaneLocallyL2 U v) :=
    tendsto_local_lp (p := 2) (by norm_num) (by simp) hwx.1 hv K hK hKU
  apply (by simpa using ((hT hu).add (hT hx)).add (hT hy) :
    Tendsto (fun r =>
      eLpNorm (localized U r u - u) 2 (planeArea.restrict K) +
      eLpNorm (localized U r dx - dx) 2 (planeArea.restrict K) +
      eLpNorm (localized U r dy - dy) 2 (planeArea.restrict K)) SmallRadii (𝓝 0)).congr'
  filter_upwards [eventually_small hδ] with r hr
  have hInt : K ⊆ MollifySpec.interior U r := fun z hz =>
    ⟨δ, hr, (closedBall_subset_cthickening hz δ).trans hCU⟩
  have eqD {v : ℂ → 𝕜} {e : ℂ} (hw : QcSpec.HasWeakPartial U e u v) :
      (localized U r v - v) =ᵐ[planeArea.restrict K] (planePartial e (localized U r u) - v) := by
    filter_upwards [ae_restrict_mem hK.measurableSet (μ := planeArea)] with z hz
    simp [commute_weak_partial hw r z (hInt hz)]
  rw [eLpNorm_congr_ae (eqD hwx), eLpNorm_congr_ae (eqD hwy)]


theorem commute_measure_derivative : MollifySpec.commute_measure_derivative := by
  intro U u ν es hU hu hweak r z hz
  obtain ⟨φ, hφU, hφ⟩ := translate_kernel_test (𝕜 := ℝ) hz
  have hφ' : (φ : ℂ → ℝ) = fun w => kernel r (z-w) := by simpa using hφ
  have h := hweak φ hφU
  rw [local_iterPartial_formula hU.measurableSet hu hz]
  change _ = MollifySpec.signedIntegralOn U ν (fun w => kernel r (z-w))
  rw [← hφ', h]
  change _ = (-1 : ℝ)^es.length * ∫ w in U, u w * iterPartial es (φ : ℂ → ℝ) w ∂planeArea
  rw [hφ', iterPartial_reflection (kernel_smooth r), ← integral_const_mul]
  have hs : ∀ n : ℕ, (-1 : ℝ)^n * (-1 : ℝ)^n = 1 := fun n => by
    rw [← mul_pow]
    norm_num
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  simp only [smul_eq_mul]
  rw [mul_left_comm (u w), ← mul_assoc, hs, one_mul, mul_comm]

private theorem test_product_integrable {U : Set ℂ} {u f : ℂ → ℝ}
    (hU : IsOpen U) (hu : LocallyIntegrableOn u U planeArea)
    (hf : Continuous f) (hfc : HasCompactSupport f) (hfs : tsupport f ⊆ U) :
    Integrable (fun w => u w * f w) (planeArea.restrict U) := by
  have hli := hu.continuousOn_mul hf.continuousOn hU.isLocallyClosed
  have hi := hli.integrableOn_compact_subset hfs hfc.isCompact
  have hglobal := (integrable_indicator_iff hfc.isCompact.measurableSet).2 hi
  have hEq : (tsupport f).indicator (fun w => f w * u w) = fun w => u w * f w := by
    funext w
    by_cases hw : w ∈ tsupport f
    · simp [hw, mul_comm]
    · have h0 : f w = 0 := notMem_support.mp fun hs => hw (subset_tsupport _ hs)
      simp [hw, h0]
  rw [hEq] at hglobal
  exact hglobal.integrableOn

theorem commute_measure_laplacian : MollifySpec.commute_measure_laplacian := by
  intro U u ν hU hu hweak r z hz
  obtain ⟨φ, hφU, hφ⟩ := translate_kernel_test (𝕜 := ℝ) hz
  have hφ' : (φ : ℂ → ℝ) = fun w => kernel r (z-w) := by simpa using hφ
  have h := hweak φ hφU
  rw [local_iterPartial_formula hU.measurableSet hu hz, local_iterPartial_formula hU.measurableSet hu hz]
  change _ = MollifySpec.signedIntegralOn U ν (fun w => kernel r (z-w))
  rw [← hφ', h]
  have hint (es : List ℂ) :
      Integrable (fun w => u w * iterPartial es (φ : ℂ → ℝ) w) (planeArea.restrict U) := by
    have hsub := iterPartial_support (φ : ℂ → ℝ) es
    exact test_product_integrable hU hu (iterPartial_smooth φ.contDiff es).continuous
      (φ.hasCompactSupport.of_isClosed_subset (isClosed_tsupport _) hsub)
      (hsub.trans hφU)
  change _ = ∫ w in U, u w * (iterPartial [1, 1] (φ : ℂ → ℝ) w +
    iterPartial [Complex.I, Complex.I] (φ : ℂ → ℝ) w) ∂planeArea
  simp_rw [mul_add]
  rw [integral_add (hint _) (hint _), hφ', iterPartial_reflection (kernel_smooth r),
    iterPartial_reflection (kernel_smooth r)]
  simp only [List.length_cons, List.length_nil, Nat.zero_add, smul_eq_mul]
  norm_num
  simp_rw [mul_comm (u _)]


private theorem measure_convolution_smooth (μ : Measure ℂ) [IsFiniteMeasure μ] (r : radius) :
    ContDiff ℝ ∞ (fun z => ∫ w, kernel r (z-w) ∂μ) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  let L : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := lsmul ℝ ℝ
  have hm : LocallyIntegrable (1 : ℂ → ℝ) μ :=
    (integrable_const (1 : ℝ)).locallyIntegrable
  have hkernel : ContDiff ℝ ∞ (fun p : ℂ × ℂ => kernel r (p.1 + p.2)) :=
    (kernel_smooth r).comp (contDiff_fst.add contDiff_snd)
  have hsupp (p w : ℂ) (hp : p ∈ ball z 1) (hw : w ∉ closedBall (-z) (r.1 + 1)) :
      kernel r (p+w) = 0 := by
    apply notMem_support.mp
    intro h
    apply hw
    have h₁ : ‖p+w‖ < r.1 := by simpa only [mem_ball, dist_zero_right] using kernel_support r h
    have h₂ : ‖z-p‖ < 1 := by simpa only [mem_ball, dist_eq_norm, norm_sub_rev] using hp
    rw [mem_closedBall, dist_eq_norm, sub_neg_eq_add, show w+z = (p+w)+(z-p) by abel]
    exact (norm_add_le _ _).trans (by linarith)
  have h := contDiffOn_convolution_right_with_param_comp (μ := μ) L
    (v := fun _ : ℂ => (0 : ℂ)) contDiffOn_const isOpen_ball (isCompact_closedBall (-z) (r.1+1))
    hsupp hm hkernel.contDiffOn
  have h' : ContDiffOn ℝ ∞ (fun p => ∫ w, kernel r (p-w) ∂μ) (ball z 1) := by
    simpa only [convolution_def, L, lsmul_apply, Pi.one_apply, one_smul, zero_sub, sub_eq_add_neg, zero_add] using h
  exact h'.contDiffAt (ball_mem_nhds z zero_lt_one)

theorem smooth_measure_contDiff : MollifySpec.smooth_measure_contDiff := by
  intro U r ν
  exact (measure_convolution_smooth (ν.toJordanDecomposition.posPart.restrict U) r).sub
    (measure_convolution_smooth (ν.toJordanDecomposition.negPart.restrict U) r)

private theorem measure_smoothing_mass (r : radius) (μ : Measure ℂ) [IsFiniteMeasure μ] :
    Integrable (fun z => ∫ w, kernel r (z-w) ∂μ) planeArea ∧
      (∫ z, ∫ w, kernel r (z-w) ∂μ ∂planeArea) = μ.real univ := by
  let f : ℂ × ℂ → ℝ := fun p => kernel r (p.1-p.2)
  have hf : Continuous f := (kernel_smooth r).continuous.comp (continuous_fst.sub continuous_snd)
  have hnorm (w : ℂ) : (∫ z, ‖f (z,w)‖ ∂planeArea) = 1 := by
    simp_rw [f, Real.norm_of_nonneg ((kernel_properties r).2.1 _)]
    exact (measurePreserving_sub_right planeArea w).integral_comp (MeasurableEquiv.subRight w).measurableEmbedding (kernel r) |>.trans
      (kernel_properties r).2.2.2.2
  have hi : Integrable f (planeArea.prod μ) := by
    apply (integrable_prod_iff' hf.aestronglyMeasurable).2
    constructor
    · filter_upwards with w
      exact (measurePreserving_sub_right planeArea w).integrable_comp_of_integrable
        ((kernel_smooth r).continuous.integrable_of_hasCompactSupport (kernel_compact r))
    · simp_rw [hnorm]
      exact integrable_const 1
  refine ⟨hi.integral_prod_left, ?_⟩
  rw [integral_integral_swap (f := fun z w => kernel r (z-w)) hi]
  have h (w : ℂ) : (∫ z, kernel r (z-w) ∂planeArea) = 1 := by
    simpa only [f, Real.norm_of_nonneg ((kernel_properties r).2.1 _)] using hnorm w
  simp_rw [h]
  simp

theorem smooth_measure_bound : MollifySpec.smooth_measure_bound := by
  intro U r ν
  let μ := ν.toJordanDecomposition.posPart.restrict U
  let νn := ν.toJordanDecomposition.negPart.restrict U
  obtain ⟨hp, hP⟩ := measure_smoothing_mass r μ
  obtain ⟨hn, hN⟩ := measure_smoothing_mass r νn
  let p := fun z => ∫ w, kernel r (z-w) ∂μ
  let n := fun z => ∫ w, kernel r (z-w) ∂νn
  change Integrable (p - n) planeArea ∧ (∫ z, ‖p z - n z‖ ∂planeArea) ≤ _
  refine ⟨hp.sub hn, ?_⟩
  have hpp x : 0 ≤ p x := integral_nonneg (fun w => (kernel_properties r).2.1 (x-w))
  have hnp x : 0 ≤ n x := integral_nonneg (fun w => (kernel_properties r).2.1 (x-w))
  calc
    _ ≤ ∫ z, p z + n z ∂planeArea := by
      apply integral_mono (hp.sub hn).norm (hp.add hn)
      intro x
      change ‖p x - n x‖ ≤ p x + n x
      simpa only [Real.norm_of_nonneg (hpp x), Real.norm_of_nonneg (hnp x)] using norm_sub_le (p x) (n x)
    _ = (ν.totalVariation U).toReal := by
      rw [integral_add hp hn, hP, hN]
      simp only [Measure.real, μ, νn, Measure.restrict_apply_univ, SignedMeasure.totalVariation, Measure.add_apply]
      rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]


theorem dense_plane_tests : MollifySpec.dense_plane_tests := by
  intro 𝕜 _ U u hu ε hε
  let Ω : Set ℂ := U
  let μ := planeArea.restrict Ω
  obtain ⟨a, ha, haε⟩ := exists_between hε
  let b := a.toReal
  have hab : ENNReal.ofReal b = a := ENNReal.ofReal_toReal haε.ne_top
  have hbε : ENNReal.ofReal b < ε := hab.trans_lt haε
  have hb' : 0 < b := ENNReal.toReal_pos ha.ne' haε.ne_top
  have hε₁ : 0 < b / 2 := half_pos hb'
  obtain ⟨g, hgc, hg, hgu⟩ := hu.exist_eLpNorm_sub_le (by simp : (2 : ℝ≥0∞) ≠ ⊤)
    (by norm_num) hε₁
  have hgLp : MemLp g 2 μ := hg.continuous.memLp_of_hasCompactSupport hgc
  obtain ⟨δ, hδ, hsmall⟩ := hgLp.eLpNorm_indicator_le (by norm_num) (by simp)
    (ENNReal.ofReal_pos.mpr hε₁)
  let A := Ω ∩ tsupport g
  have hAm : MeasurableSet A := U.isOpen.measurableSet.inter (isClosed_tsupport _).measurableSet
  obtain ⟨K, hKA, hK, hδK⟩ := hAm.exists_isCompact_sdiff_lt (μ := planeArea)
    (ne_top_of_le_ne_top hgc.measure_lt_top.ne (measure_mono inter_subset_right)) hδ.ne'
  obtain ⟨χ, hχ, hχc, hχS, hχ01, V, hV, hKV, hχone⟩ :=
    exists_cutoff hK U.isOpen (hKA.trans inter_subset_left)
  let φ : PlaneTest U 𝕜 :=
    ⟨fun x => χ x • g x, hχ.smul hg, hχc.smul_right, (tsupport_smul_subset_left χ g).trans hχS⟩
  have hφLp : MemLp (φ : ℂ → 𝕜) 2 μ := φ.continuous.memLp_of_hasCompactSupport φ.hasCompactSupport
  have hsmall' : eLpNorm (g - (φ : ℂ → 𝕜)) 2 μ ≤ ENNReal.ofReal (b / 2) := by
    have hmem : μ (A \ K) ≤ δ := (Measure.restrict_apply_le (μ := planeArea) Ω (A \ K)).trans hδK.le
    refine (eLpNorm_mono_ae (hgLp.sub hφLp).aestronglyMeasurable ?_).trans (hsmall (A \ K) (hAm.diff hK.measurableSet).nullMeasurableSet hmem)
    filter_upwards [ae_restrict_mem U.isOpen.measurableSet (μ := planeArea)] with x hx
    change ‖g x - χ x • g x‖ ≤ ‖(A \ K).indicator g x‖
    by_cases hgx : x ∈ tsupport g
    · by_cases hxK : x ∈ K
      · simp [show χ x = 1 from hχone (hKV hxK)]
      · rw [indicator_of_mem (show x ∈ A \ K from ⟨⟨hx, hgx⟩, hxK⟩)]
        have heq : g x - χ x • g x = (1 - χ x) • g x := by rw [sub_smul, one_smul]
        rw [heq, norm_smul]
        have h0 : 0 ≤ 1 - χ x := sub_nonneg.mpr (hχ01 x).2
        have h1 : 1 - χ x ≤ 1 := sub_le_self _ (hχ01 x).1
        rw [Real.norm_of_nonneg h0]
        exact mul_le_of_le_one_left (norm_nonneg _) h1
    · have hz : g x = 0 := notMem_support.mp fun h => hgx (subset_tsupport _ h)
      simp [hz]
  refine ⟨φ, ?_⟩
  have hEq : u - (φ : ℂ → 𝕜) = (u - g) + (g - (φ : ℂ → 𝕜)) := by abel
  rw [hEq]
  refine (eLpNorm_add_le (by norm_num : 1 ≤ (2 : ℝ≥0∞))).trans_lt ?_
  calc
    _ ≤ ENNReal.ofReal (b / 2) + ENNReal.ofReal (b / 2) := add_le_add hgu hsmall'
    _ = ENNReal.ofReal b := by rw [← ENNReal.ofReal_add hε₁.le hε₁.le, add_halves]
    _ < ε := hbε


private theorem raw_lower (r : radius) :
    planeArea.real (closedBall 0 (r.1 / 2)) ≤ ∫ w, rawKernel r w ∂planeArea := by
  have heq : (∫ _ in closedBall (0 : ℂ) (r.1/2), (1 : ℝ) ∂planeArea) =
      planeArea.real (closedBall 0 (r.1/2)) := by rw [setIntegral_const, smul_eq_mul, mul_one]
  rw [← heq, ← integral_indicator isClosed_closedBall.measurableSet]
  apply integral_mono ((integrable_indicator_iff isClosed_closedBall.measurableSet).2
    (integrableOn_const (isCompact_closedBall _ _).measure_lt_top.ne))
    ((raw_smooth r).continuous.integrable_of_hasCompactSupport (raw_compact r))
  intro z
  by_cases hz : z ∈ closedBall (0 : ℂ) (r.1 / 2)
  · simp [hz, raw_one r hz]
  · simpa [hz] using raw_nonneg r z

private theorem kernel_upper (r : radius) (z x : ℂ) :
    kernel r z ≤ 4 / planeArea.real (closedBall x r.1) := by
  have hhalf : 0 < planeArea.real (closedBall (0 : ℂ) (r.1 / 2)) :=
    ENNReal.toReal_pos (measure_closedBall_pos planeArea _ (half_pos r.2)).ne'
      (isCompact_closedBall (0 : ℂ) (r.1 / 2)).measure_lt_top.ne
  have hrad : planeArea.real (closedBall x r.1) = 4 * planeArea.real (closedBall 0 (r.1/2)) := by
    rw [Measure.addHaar_real_closedBall' planeArea x r.2.le,
      Measure.addHaar_real_closedBall' planeArea 0 (half_pos r.2).le, Complex.finrank_real_complex]
    ring
  calc
    _ ≤ 1 / planeArea.real (closedBall (0 : ℂ) (r.1 / 2)) :=
      div_le_div₀ (by norm_num) (Real.smoothTransition.le_one _) hhalf (raw_lower r)
    _ = _ := by rw [hrad]; field_simp

private theorem shifted_kernel_mass (r : radius) (z : ℂ) :
    (∫ w, kernel r (z-w) ∂planeArea) = 1 := by
  rw [← integral_neg_eq_self]
  simp only [sub_neg_eq_add, integral_add_left_eq_self, (kernel_properties r).2.2.2.2]

private theorem ae_tendsto_smooth {u : ℂ → ℂ} (hu : LocallyIntegrable u planeArea) :
    ∀ᵐ x ∂planeArea, Tendsto (fun r => smooth r u x) SmallRadii (𝓝 (u x)) := by
  filter_upwards [(Besicovitch.vitaliFamily planeArea).ae_tendsto_average_norm_sub hu] with x hx
  have h := (hx.comp (Besicovitch.tendsto_filterAt planeArea x)).comp radius_tendsto_pos
  apply tendsto_integral_smul_of_tendsto_average_norm_sub 4 h
  · exact Eventually.of_forall fun r => hu.integrableOn_isCompact (isCompact_closedBall x r.1)
  · exact tendsto_const_nhds.congr fun r => (shifted_kernel_mass r x).symm
  · refine Eventually.of_forall fun r w hw => ?_
    have hs : dist (x-w) 0 < r.1 := kernel_support r hw
    simpa only [mem_closedBall, dist_zero_right, dist_eq_norm, sub_zero, norm_sub_rev] using hs.le
  · exact Eventually.of_forall fun r w => by
      rw [abs_of_nonneg ((kernel_properties r).2.1 _)]
      exact kernel_upper r _ x

theorem approximates_bounded_coefficient : MollifySpec.approximates_bounded_coefficient := by
  intro β k hβ hk hbound
  let r (j : ℕ) : radius := ⟨1 / ((j : ℝ) + 1), by positivity⟩
  let B (j : ℕ) := closedBall (0 : ℂ) ((j : ℝ) + 1)
  have hβloc : LocallyIntegrable β planeArea := by
    rw [locallyIntegrable_iff]
    intro C hC
    exact IntegrableOn.of_bound hC.measure_lt_top hβ.restrict k (ae_restrict_of_ae hbound)
  have hr : Tendsto r atTop SmallRadii := by
    rw [SmallRadii, tendsto_comap_iff]
    exact tendsto_one_div_add_atTop_nhds_zero_nat
  refine ⟨fun j => smooth (r j) ((B j).indicator β), ?_, ?_⟩
  · intro j
    have hC : IsCompact (B j) := isCompact_closedBall _ _
    have hβj : Integrable ((B j).indicator β) planeArea :=
      (integrable_indicator_iff hC.measurableSet).2 (hβloc.integrableOn_isCompact hC)
    have hβjc : HasCompactSupport ((B j).indicator β) :=
      HasCompactSupport.of_support_subset_isCompact hC support_indicator_subset
    refine ⟨smooth_global hβj.locallyIntegrable _, ?_, ?_⟩
    · change HasCompactSupport (smooth (r j) ((B j).indicator β))
      rw [smooth_eq_convolution]
      exact (kernel_compact _).convolution (lsmul ℝ ℝ) hβjc
    · intro x
      have hc : Continuous (fun w => kernel (r j) (x-w)) :=
        (kernel_smooth (r j)).continuous.comp (continuous_const.sub continuous_id)
      have hcompact : HasCompactSupport (fun w => kernel (r j) (x-w)) := by
        apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x (r j).1)
        intro w hw
        have hs : dist (x-w) 0 < (r j).1 := kernel_support _ hw
        simpa only [mem_closedBall, dist_zero_right, dist_eq_norm, sub_zero, norm_sub_rev] using hs.le
      refine (norm_integral_le_of_norm_le ((hc.integrable_of_hasCompactSupport hcompact).mul_const k)
        ?_).trans_eq ?_
      · filter_upwards [hbound] with y hy
        rw [norm_smul, Real.norm_of_nonneg ((kernel_properties (r j)).2.1 _)]
        apply mul_le_mul_of_nonneg_left _ ((kernel_properties (r j)).2.1 _)
        by_cases h : y ∈ B j <;> simp [h, hy, hk]
      · rw [integral_mul_const, shifted_kernel_mass, one_mul]
  · filter_upwards [ae_tendsto_smooth hβloc] with x hx
    apply (hx.comp hr).congr'
    have hlarge : ∀ᶠ j : ℕ in atTop, ‖x‖ < (j : ℝ) :=
      tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop _)
    have hsmall : ∀ᶠ j : ℕ in atTop, (r j).1 < 1 := hr.eventually (eventually_small zero_lt_one)
    filter_upwards [hlarge, hsmall] with j hj hj'
    apply smooth_locality
    intro y hy
    have hy' : ‖y-x‖ ≤ (r j).1 := by simpa only [mem_closedBall, dist_eq_norm] using hy
    have hB : y ∈ B j := by
      change dist y 0 ≤ (j : ℝ) + 1
      rw [dist_zero_right]
      linarith [norm_sub_norm_le y x]
    exact (indicator_of_mem hB β).symm


section Sphere

open D12Complex (SphereCoordinate sphereCoordinate)
open DiskSpec (S)

private theorem coordinate_homeomorph (c : SphereCoordinate) :
    IsOpen (sphereCoordinate c).source ∧ IsOpen (sphereCoordinate c).target ∧
      ∃ e : PartialHomeomorph S ℂ, e.toPartialEquiv = sphereCoordinate c := by
  cases c
  · exact D12Complex.finiteChart_homeomorph
  · exact D12Complex.infinityChart_homeomorph

private theorem coordinate_inv_continuous (c : SphereCoordinate) :
    Continuous (sphereCoordinate c).symm := by
  cases c
  · exact D12Complex.continuous_sphereFinite
  · exact D12Complex.continuous_infinityParametrization

private theorem coordinate_change_smooth {c d : SphereCoordinate} {z : ℂ}
    (hd : z ∈ (sphereCoordinate d).target)
    (hc : (sphereCoordinate d).symm z ∈ (sphereCoordinate c).source) :
    ContDiffAt ℝ ∞ (fun w => sphereCoordinate c ((sphereCoordinate d).symm w)) z := by
  let x := (sphereCoordinate d).symm z
  have hdx : x ∈ (sphereCoordinate d).source := (sphereCoordinate d).map_target hd
  obtain ⟨V, hzV, hV, hf⟩ := D12Complex.sphereCoordinate_transition d c x hdx hc
  rw [(sphereCoordinate d).right_inv hd] at hzV
  have hf' : DifferentiableOn ℂ (fun w => sphereCoordinate c ((sphereCoordinate d).symm w)) V :=
    fun w hw => (hf w hw).differentiableWithinAt
  have hana := hf'.analyticAt (hV.mem_nhds hzV)
  exact (hana.restrictScalars (𝕜 := ℝ)).contDiffAt

private theorem sphere_cutoff {K V : Set S} {c : SphereCoordinate}
    (hK : IsCompact K) (hV : IsOpen V) (hKV : K ⊆ V)
    (hVc : V ⊆ (sphereCoordinate c).source) :
    ∃ f : S → ℝ, tsupport f ⊆ V ∧ (∀ x, 0 ≤ f x) ∧ EqOn f 1 K ∧
      ∀ d, ContDiffOn ℝ ∞ (f ∘ (sphereCoordinate d).symm) (sphereCoordinate d).target := by
  classical
  let e := sphereCoordinate c
  let V' := e.target ∩ e.symm ⁻¹' V
  have hV' : IsOpen V' := (coordinate_homeomorph c).2.1.inter
    (hV.preimage (coordinate_inv_continuous c))
  have he : ContinuousOn e e.source := by
    obtain ⟨a, ha⟩ := (coordinate_homeomorph c).2.2
    change ContinuousOn (sphereCoordinate c) (sphereCoordinate c).source
    rw [← ha]
    exact a.continuousOn
  have hK' : IsCompact (e '' K) := hK.image_of_continuousOn (he.mono (hKV.trans hVc))
  have hKV' : e '' K ⊆ V' := by
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨e.map_source (hVc (hKV hx)), ?_⟩
    simpa only [mem_preimage, e.left_inv (hVc (hKV hx))] using (hKV hx)
  obtain ⟨g, hg, hgc, hgV, hg01, _, _, hgK, hgOne⟩ := exists_cutoff hK' hV' hKV'
  let f : S → ℝ := e.source.indicator (g ∘ e)
  let CK : Set S := e.symm '' tsupport g
  have hCK : IsCompact CK := hgc.isCompact.image (coordinate_inv_continuous c)
  have hCKV : CK ⊆ V := by
    rintro _ ⟨z, hz, rfl⟩
    exact (hgV hz).2
  have hS : tsupport f ⊆ CK := by
    apply closure_minimal _ hCK.isClosed
    intro x hx
    change f x ≠ 0 at hx
    by_cases heX : x ∈ e.source
    · refine ⟨e x, subset_tsupport _ ?_, e.left_inv heX⟩
      simpa [f, heX] using hx
    · simp [f, heX] at hx
  refine ⟨f, hS.trans hCKV, ?_, ?_, ?_⟩
  · intro x
    by_cases hx : x ∈ e.source
    · change 0 ≤ e.source.indicator (g ∘ e) x
      rw [indicator_of_mem hx]
      exact (hg01 (e x)).1
    · simp [f, hx]
  · intro x hx
    have hxS : x ∈ e.source := hVc (hKV hx)
    change e.source.indicator (g ∘ e) x = (1 : ℝ)
    rw [indicator_of_mem hxS]
    exact hgOne (hgK (mem_image_of_mem _ hx))
  · intro d z hz
    let a := sphereCoordinate d
    by_cases hzC : a.symm z ∈ e.source
    · have hloc : f ∘ a.symm =ᶠ[𝓝 z] (fun w => g (e (a.symm w))) := by
        filter_upwards [(coordinate_inv_continuous d).continuousAt
          ((coordinate_homeomorph c).1.mem_nhds hzC)] with w hw
        change e.source.indicator (g ∘ e) (a.symm w) = _
        rw [indicator_of_mem (show a.symm w ∈ e.source from hw)]
        rfl
      exact ((hg.contDiffAt.comp z (coordinate_change_smooth hz hzC)).congr_of_eventuallyEq
        hloc).contDiffWithinAt
    · have hl : f ∘ a.symm =ᶠ[𝓝 z] (fun _ => 0) := by
        have hzOutside : a.symm z ∈ CKᶜ := fun h => hzC (hVc (hCKV h))
        filter_upwards [(coordinate_inv_continuous d).continuousAt
          (hCK.isClosed.isOpen_compl.mem_nhds hzOutside)] with w hw
        exact notMem_support.mp fun hs => hw (hS (subset_tsupport _ hs))
      exact (contDiffAt_const.congr_of_eventuallyEq hl).contDiffWithinAt

theorem sphere_partition : MollifySpec.sphere_partition := by
  classical
  intro n V c hV hcover hcharts
  obtain ⟨K, hKcover, _, hKV, hK⟩ :=
    exists_subset_iUnion_compact_subset_t2space (s := (univ : Set S)) isCompact_univ hV
      (fun _ _ => Set.toFinite _) (by rw [hcover])
  choose g hgS hg0 hg1 hgSm using fun i =>
    sphere_cutoff (c := c i) (hK i) (hV i) (hKV i) (hcharts i)
  let sumG : S → ℝ := fun x => ∑ i, g i x
  have hsum (x : S) : 0 < sumG x := by
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hKcover (mem_univ x))
    have h := Finset.single_le_sum (f := fun i => g i x) (fun i _ => hg0 i x) (Finset.mem_univ i)
    rw [hg1 i hi] at h
    exact zero_lt_one.trans_le h
  let χ : Fin n → S → ℝ := fun i x => g i x / sumG x
  refine ⟨χ, fun i => ⟨?_, fun x => div_nonneg (hg0 i x) (hsum x).le⟩, ?_, ?_⟩
  · refine (closure_mono (show support (χ i) ⊆ support (g i) from ?_)).trans (hgS i)
    intro x hx
    change g i x ≠ 0
    intro hx0
    exact hx (by simp [χ, hx0])
  · intro x
    change (∑ i, g i x / sumG x) = 1
    rw [← Finset.sum_div, show (∑ i, g i x) = sumG x from rfl, div_self (hsum x).ne']
  · intro i d
    exact (hgSm i d).div (ContDiffOn.sum (fun j _ => hgSm j d)) (fun z _ => (hsum _).ne')

end Sphere

end YeChenII.Mollify
