import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.Mollify
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.WeakData
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Geometry.Manifold.PartitionOfUnity
import MathGenome.Internal.FourierSobolev.P102.U2.ApproximateIdentities

open Filter MeasureTheory Set Function Metric TopologicalSpace ContinuousLinearMap
open scoped ContDiff ENNReal Topology Convolution

noncomputable section

namespace YeChenExp.Mollify

local notation "planeArea" => Specs.YeChenExp.Base.planeArea

abbrev Radius := Specs.YeChenExp.Mollify.Radius
abbrev bump := Specs.YeChenExp.Mollify.bump
abbrev kernel := Specs.YeChenExp.Mollify.kernel
abbrev smooth := @Specs.YeChenExp.Mollify.smooth
abbrev localSmooth := @Specs.YeChenExp.Mollify.localSmooth
abbrev smallRadii := Specs.YeChenExp.Mollify.smallRadii
abbrev innerDomain := Specs.YeChenExp.Mollify.innerDomain

theorem isOpen_innerDomain : Specs.YeChenExp.Mollify.isOpen_innerDomain_type := by
  intro U r
  rw [isOpen_iff_mem_nhds]
  rintro z ⟨s, hrs, hs⟩
  refine mem_of_superset (ball_mem_nhds z (half_pos (sub_pos.mpr hrs))) ?_
  intro w hw
  refine ⟨(r.val + s) / 2, by linarith, ?_⟩
  intro y hy
  apply hs
  rw [mem_ball] at hw
  rw [mem_closedBall] at hy ⊢
  linarith [dist_triangle y w z]

theorem kernel_properties : Specs.YeChenExp.Mollify.kernel_properties_type := by
  intro r
  exact ⟨(bump r).contDiff_normed, (bump r).nonneg_normed,
    (bump r).tsupport_normed_eq, (bump r).integral_normed⟩

private theorem kernel_support (r : Radius) : support (kernel r) ⊆ ball 0 r.val :=
  (bump r).support_normed_eq.subset

private theorem kernel_compact (r : Radius) : HasCompactSupport (kernel r) :=
  (bump r).hasCompactSupport_normed

private theorem kernel_smooth (r : Radius) : ContDiff ℝ ∞ (kernel r) :=
  (kernel_properties r).1

private def cutoff {𝕜 : Type} [RCLike 𝕜] (χ : ℂ → ℝ) (u : ℂ → 𝕜) : ℂ → 𝕜 :=
  fun x => χ x • u x

private theorem exists_cutoff {K U : Set ℂ} (hK : IsCompact K) (hU : IsOpen U)
    (hKU : K ⊆ U) :
    ∃ χ : ℂ → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ U ∧
      (∀ x, χ x ∈ Icc 0 1) ∧ (∃ V : Set ℂ, IsOpen V ∧ K ⊆ V ∧ EqOn χ 1 V) := by
  obtain ⟨L, hL, hLc, hKL, hLU⟩ := exists_compact_closed_between hK hU hKU
  obtain ⟨V, hV, hLV, hVU, hVc⟩ :=
    exists_open_between_and_isCompact_closure hL hU hLU
  obtain ⟨χ, hχ, hχ01, hχsupp, hχone⟩ := exists_contDiff_support_eq_eq_one_iff hV hLc hLV
  have hsupport : tsupport χ = closure V := congrArg closure hχsupp
  exact ⟨χ, hχ, by simpa only [HasCompactSupport, hsupport] using hVc,
    hsupport ▸ hVU, fun x => hχ01 (mem_range_self x),
    interior L, isOpen_interior, hKL, fun x hx => (hχone x).1 (interior_subset hx)⟩

private theorem smooth_eq_convolution {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (r : Radius) (u : ℂ → E) :
    smooth r u = kernel r ⋆[lsmul ℝ ℝ, planeArea] u := by
  funext z
  rw [convolution_lsmul_swap]
  rfl

private theorem smooth_global {𝕜 : Type} [RCLike 𝕜] {v : ℂ → 𝕜}
    (hv : LocallyIntegrable v planeArea) (r : Radius) :
    ContDiff ℝ ∞ (smooth r v) := by
  rw [smooth_eq_convolution]
  exact (kernel_compact r).contDiff_convolution_left (lsmul ℝ ℝ) (kernel_smooth r) hv

private theorem smooth_locality {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : Radius} {u v : ℂ → E} {z : ℂ}
    (h : EqOn u v (closedBall z r.1)) : smooth r u z = smooth r v z := by
  apply integral_congr_ae
  filter_upwards with w
  by_cases hw : w ∈ closedBall z r.1
  · rw [h hw]
  · have hk : kernel r (z-w) = 0 := by
      by_contra hn
      have hs := (subset_tsupport (kernel r) hn)
      rw [(kernel_properties r).2.2.1] at hs
      exact hw (by simpa only [mem_closedBall, dist_zero_right, dist_eq_norm, sub_zero, norm_sub_rev] using hs)
    simp [hk]

private theorem local_agreement {𝕜 : Type} [RCLike 𝕜] {U : Set ℂ} {u : ℂ → 𝕜}
    {r : Radius} {z : ℂ} (hz : z ∈ innerDomain U r) :
    ∃ K : Set ℂ, IsCompact K ∧ K ⊆ U ∧
      localSmooth U r u =ᶠ[𝓝 z] smooth r (K.indicator u) := by
  obtain ⟨s, hrs, hK⟩ := hz
  refine ⟨closedBall z s, isCompact_closedBall _ _, hK, ?_⟩
  filter_upwards [ball_mem_nhds z (sub_pos.mpr hrs)] with x hx
  apply smooth_locality
  intro w hw
  have hwK : w ∈ closedBall z s := by
    simp only [mem_closedBall, mem_ball] at hw hx ⊢
    linarith [dist_triangle w x z]
  simp [hK hwK, hwK]

theorem smooth_locally_integrable : Specs.YeChenExp.Mollify.smooth_locally_integrable_type := by
  intro 𝕜 _ U u hU hu r z hz
  obtain ⟨K, hK, hKU, hEq⟩ := local_agreement (u := u) hz
  have hi : Integrable (K.indicator u) planeArea :=
    (integrable_indicator_iff hK.measurableSet).2 (hu.integrableOn_compact_subset hKU hK)
  exact ((smooth_global hi.locallyIntegrable r).contDiffAt.congr_of_eventuallyEq hEq).contDiffWithinAt

private theorem pairing_eq_global {𝕜 : Type} [RCLike 𝕜]
    {U : Set ℂ} {u φ : ℂ → 𝕜} (hU : MeasurableSet U) (hφ : support φ ⊆ U) :
    (∫ x in U, u x * φ x ∂planeArea) = ∫ x, u x * φ x ∂planeArea := by
  rw [← integral_indicator hU]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ U
  · simp [hx]
  · have hzero : φ x = 0 := notMem_support.mp (fun he => hx (hφ he))
    simp [hx, hzero]

theorem ae_eq_of_tests : Specs.YeChenExp.Mollify.ae_eq_of_tests_type := by
  intro 𝕜 _ U u v hU hu hv h
  have hz := hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero (hu.sub hv) (by
    intro g hg hgc hgs
    let φ : ℂ → 𝕜 := fun x => algebraMap ℝ 𝕜 (g x)
    have hφsupp : tsupport φ ⊆ tsupport g :=
      closure_mono (fun x hx hxzero => hx (by simp [φ, hxzero]))
    have hφsm : ContDiff ℝ ∞ φ := (algebraMapCLM ℝ 𝕜).contDiff.comp hg
    have hφc : HasCompactSupport φ := hgc.of_isClosed_subset (isClosed_tsupport _) hφsupp
    have hp := (subset_tsupport φ).trans (hφsupp.trans hgs)
    have heq := h φ hφsm hφc (hφsupp.trans hgs)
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


private theorem radius_tendsto : Tendsto (Subtype.val : Radius → ℝ) smallRadii (𝓝 0) :=
  tendsto_comap

private theorem radius_tendsto_pos : Tendsto (Subtype.val : Radius → ℝ) smallRadii (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.2 ⟨radius_tendsto, Eventually.of_forall fun r : Radius => r.2⟩

private theorem eventually_small {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ r : Radius in smallRadii, r.1 < δ :=
  radius_tendsto.eventually (gt_mem_nhds hδ)

private theorem kernelLp {𝕜 : Type} [RCLike 𝕜] {p : ℝ≥0∞} (hp : 1 ≤ p) (hpt : p ≠ ⊤)
    {u : ℂ → 𝕜} (hu : MemLp u p planeArea) :
    Tendsto (fun r => eLpNorm (smooth r u - u) p planeArea) smallRadii (𝓝 0) := by
  let k (t : ℝ) (z : ℂ) : 𝕜 := if h : 0 < t then algebraMap ℝ 𝕜 (kernel ⟨t,h⟩ z) else 0
  have hk (r : Radius) (z : ℂ) : k r.1 z = algebraMap ℝ 𝕜 (kernel r z) := dite_eq_left r.2
  have hnorm (r : Radius) : (fun z => ‖k r.1 z‖) = kernel r := by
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
        (kernel_compact ⟨t,ht⟩)), (kernel_properties ⟨t,ht⟩).2.2.2]
      exact map_one (algebraMap ℝ 𝕜)
    · intro t ht
      rw [hnorm ⟨t,ht⟩, (kernel_properties ⟨t,ht⟩).2.2.2]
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

theorem eventually_subset_innerDomain :
    Specs.YeChenExp.Mollify.eventually_subset_innerDomain_type := by
  intro U K hU hK hKU
  obtain ⟨δ, hδ, _, hCU⟩ := compact_margin hK hU hKU
  filter_upwards [eventually_small hδ] with r hr z hz
  exact ⟨δ, hr, (closedBall_subset_cthickening hz δ).trans hCU⟩

theorem smooth_after_cutoff : Specs.YeChenExp.Mollify.smooth_after_cutoff_type := by
  intro 𝕜 _ U K u hU hu hK hKU
  obtain ⟨χ, hχ, hχc, hχU, hχ01, V, hV, hKV, hχV⟩ := exists_cutoff hK hU hKU
  let C := tsupport χ
  have hC : IsCompact C := hχc
  have hCu : Integrable (C.indicator u) planeArea :=
    (integrable_indicator_iff hC.measurableSet).2 (hu.integrableOn_compact_subset hχU hC)
  have hprod : cutoff χ u = fun x => χ x • C.indicator u x := by
    funext x
    by_cases hx : x ∈ C
    · rw [indicator_of_mem hx]
      rfl
    · have hz : χ x = 0 := notMem_support.mp fun h => hx (subset_tsupport _ h)
      simp [cutoff, hz]
  have hi : Integrable (cutoff χ u) planeArea := by
    rw [hprod]
    exact hCu.locallyIntegrable.integrable_smul_left_of_hasCompactSupport hχ.continuous hχc
  have hco : HasCompactSupport (cutoff χ u) := hχc.smul_right
  refine ⟨χ, hχ, hχc, hχU, hχ01, ⟨V, hV, hKV, hχV⟩,
    fun r => ⟨smooth_global hi.locallyIntegrable r, ?_⟩, ?_⟩
  · change HasCompactSupport (smooth r (cutoff χ u))
    rw [smooth_eq_convolution]
    exact (kernel_compact r).convolution (lsmul ℝ ℝ) hco
  · obtain ⟨δ, hδ, _, hCV⟩ := compact_margin hK (hV.inter hU)
      (fun x hx => ⟨hKV hx, hKU hx⟩)
    filter_upwards [eventually_small hδ] with r hr x hx
    apply smooth_locality
    intro y hy
    have h := hCV (closedBall_subset_cthickening hx δ (closedBall_subset_closedBall hr.le hy))
    have hχy : χ y = 1 := hχV h.1
    simp [hχy, h.2]

theorem tendsto_local_lp : Specs.YeChenExp.Mollify.tendsto_local_lp_type := by
  intro 𝕜 _ p hp hpt U u hU hu K hK hKU
  obtain ⟨δ, hδ, hC, hCU⟩ := compact_margin hK hU hKU
  let C := cthickening δ K
  have hCu : MemLp (C.indicator u) p planeArea :=
    (memLp_indicator_iff_restrict hC.measurableSet.nullMeasurableSet).2 (hu C hC hCU)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (kernelLp hp hpt hCu)
    (Eventually.of_forall fun _ => zero_le)
  filter_upwards [eventually_small hδ] with r hr
  have hEq : EqOn (localSmooth U r u - u) (smooth r (C.indicator u) - C.indicator u) K := by
    intro x hx
    have hxC := self_subset_cthickening (δ := δ) K hx
    rw [Pi.sub_apply, Pi.sub_apply, indicator_of_mem hxC]
    congr 1
    apply smooth_locality
    intro y hy
    have hyC := closedBall_subset_cthickening hx δ (closedBall_subset_closedBall hr.le hy)
    rw [indicator_of_mem (hCU hyC), indicator_of_mem (show y ∈ C from hyC)]
  rw [eLpNorm_congr_ae (show (localSmooth U r u - u) =ᵐ[planeArea.restrict K] _ from
    (ae_restrict_mem hK.measurableSet).mono hEq)]
  exact eLpNorm_mono_measure _ Measure.restrict_le_self

theorem tendsto_uniformly_on_compacts : Specs.YeChenExp.Mollify.tendsto_uniformly_on_compacts_type := by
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
  change dist (u x) (smooth r (U.indicator u) x) < ε
  rw [dist_comm, smooth_eq_convolution]
  apply lt_of_le_of_lt _ (half_lt_self hε)
  have hxC := self_subset_cthickening (δ := δ) K hx
  rw [← indicator_of_mem (hKU hx) u]
  apply dist_convolution_le (half_pos hε).le (kernel_support r)
    (kernel_properties r).2.1 (kernel_properties r).2.2.2 hm
  intro y hy
  have hyδ : y ∈ closedBall x δ := ball_subset_closedBall
    (ball_subset_ball (hr.trans_le (min_le_left _ _)).le hy)
  have hyC := closedBall_subset_cthickening hx δ hyδ
  rw [indicator_of_mem (hCU hyC), indicator_of_mem (hKU hx)]
  exact (hdist y hyC x hxC ((show dist y x < r.1 from hy).trans
    (hr.trans_le (min_le_right _ _)))).le



private theorem translatedKernel_test {𝕜 : Type} [RCLike 𝕜] {U : Set ℂ}
    {r : Radius} {z : ℂ} (hz : z ∈ innerDomain U r) :
    let φ : ℂ → 𝕜 := fun w => algebraMap ℝ 𝕜 (kernel r (z-w))
    ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ U := by
  dsimp only
  have hS : tsupport (fun w => algebraMap ℝ 𝕜 (kernel r (z-w))) ⊆ closedBall z r.val := by
    apply closure_minimal _ isClosed_closedBall
    intro w hw
    have h : z-w ∈ support (kernel r) := by
      contrapose hw
      simp [notMem_support.mp hw]
    simpa only [mem_closedBall, dist_eq_norm, sub_zero, norm_sub_rev] using
      (show dist (z-w) 0 ≤ r.val from (kernel_support r h).le)
  obtain ⟨s, hrs, hs⟩ := hz
  exact ⟨(algebraMapCLM ℝ 𝕜).contDiff.comp ((kernel_smooth r).comp (contDiff_const.sub contDiff_id)),
    (isCompact_closedBall z r.val).of_isClosed_subset (isClosed_tsupport _) hS,
    hS.trans ((closedBall_subset_closedBall hrs.le).trans hs)⟩

private theorem fderiv_reflection {𝕜 : Type} [RCLike 𝕜] {k : ℂ → 𝕜}
    (hk : ContDiff ℝ ∞ k) (z w : ℂ) :
    fderiv ℝ (fun t => k (z-t)) w = -fderiv ℝ k (z-w) := by
  have h := (hk.differentiable (by simp) (z-w)).hasFDerivAt.comp w
    ((hasFDerivAt_const (𝕜 := ℝ) z w).sub (hasFDerivAt_id w))
  have h' : HasFDerivAt (fun t => k (z-t)) _ w := h
  rw [h'.fderiv]
  ext x
  simp

private theorem smooth_eq_mulConvolution {𝕜 : Type} [RCLike 𝕜] (r : Radius)
    (u : ℂ → 𝕜) :
    smooth r u = u ⋆[ContinuousLinearMap.mul ℝ 𝕜, planeArea]
      (fun w => algebraMap ℝ 𝕜 (kernel r w)) := by
  ext z
  change (∫ w, kernel r (z-w) • u w ∂planeArea) =
    ∫ w, u w * algebraMap ℝ 𝕜 (kernel r (z-w)) ∂planeArea
  simp only [Algebra.smul_def, mul_comm]

/-- The convolution derivative formula tested against a real-linear combination
of derivative columns that commutes with scalar multiplication in the values. -/
private theorem commute_from_pairing {𝕜 : Type} [RCLike 𝕜]
    {U : Set ℂ} {u v : ℂ → 𝕜} (hU : IsOpen U) (hu : LocallyIntegrableOn u U planeArea)
    (D : (ℂ →L[ℝ] 𝕜) →L[ℝ] 𝕜)
    (hD : ∀ (a : 𝕜) (A : ℂ →L[ℝ] 𝕜),
      D (((ContinuousLinearMap.mul ℝ 𝕜) a).comp A) = a * D A)
    (hweak : ∀ φ : ℂ → 𝕜, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      (∫ w in U, v w * φ w ∂planeArea) = -(∫ w in U, u w * D (fderiv ℝ φ w) ∂planeArea))
    (r : Radius) (z : ℂ) (hz : z ∈ innerDomain U r) :
    D (fderiv ℝ (localSmooth U r u) z) = localSmooth U r v z := by
  let k : ℂ → 𝕜 := fun t => algebraMap ℝ 𝕜 (kernel r t)
  let L := ContinuousLinearMap.mul ℝ 𝕜
  have hk : ContDiff ℝ ∞ k := (algebraMapCLM ℝ 𝕜).contDiff.comp (kernel_smooth r)
  have hks : tsupport k ⊆ tsupport (kernel r) :=
    closure_mono (fun x hx hxzero => hx (by simp [k, hxzero]))
  have hkc : HasCompactSupport k :=
    (kernel_compact r).of_isClosed_subset (isClosed_tsupport _) hks
  have htest := translatedKernel_test (𝕜 := 𝕜) hz
  obtain ⟨s, hrs, hball⟩ := hz
  let K := closedBall z s
  have hK : IsCompact K := isCompact_closedBall _ _
  have heq : localSmooth U r u =ᶠ[𝓝 z] smooth r (K.indicator u) := by
    filter_upwards [ball_mem_nhds z (sub_pos.mpr hrs)] with x hx
    apply smooth_locality
    intro w hw
    have hwK : w ∈ K := by
      change dist w z ≤ s
      rw [mem_closedBall] at hw
      rw [mem_ball] at hx
      linarith [dist_triangle w x z]
    simp [hball hwK, hwK]
  have hi : Integrable (K.indicator u) planeArea :=
    (integrable_indicator_iff hK.measurableSet).2 (hu.integrableOn_compact_subset hball hK)
  have hk' : ContDiff ℝ 1 k := hk.of_le (by simp)
  have hd := (hkc.hasFDerivAt_convolution_right L hi.locallyIntegrable hk' z).fderiv
  have hint := (hkc.fderiv ℝ).convolutionExists_right (L.precompR ℂ) hi.locallyIntegrable
    (hk'.continuous_fderiv one_ne_zero) z
  have hw := hweak (fun w => k (z-w)) htest.1 htest.2.1 htest.2.2
  have hv : localSmooth U r v z = ∫ w in U, v w * k (z-w) ∂planeArea := by
    change (∫ w, kernel r (z-w) • U.indicator v w ∂planeArea) = _
    rw [← integral_indicator hU.measurableSet]
    apply integral_congr_ae
    filter_upwards with w
    by_cases hw : w ∈ U <;> simp [hw, k, Algebra.smul_def, mul_comm]
  rw [(heq.fderiv (𝕜 := ℝ)).eq_of_nhds, smooth_eq_mulConvolution]
  change D (fderiv ℝ ((K.indicator u) ⋆[L, planeArea] k) z) = _
  rw [hd, convolution_def, ← D.integral_comp_comm hint.integrable, hv, hw, ← integral_neg,
    ← integral_indicator hU.measurableSet]
  apply integral_congr_ae
  filter_upwards with w
  simp only [fderiv_reflection hk, map_neg, mul_neg, neg_neg]
  change D ((L (K.indicator u w)).comp (fderiv ℝ k (z-w))) = _
  rw [hD]
  by_cases hwK : w ∈ K
  · simp [hwK, hball hwK]
  · have hzero : fderiv ℝ k (z-w) = 0 := by
      apply notMem_support.mp
      intro hd
      have hmem := (tsupport_fderiv_subset ℝ) (subset_tsupport (fderiv ℝ k) hd)
      have hb := hks hmem
      rw [(kernel_properties r).2.2.1] at hb
      exact hwK ((show dist w z ≤ r.val by
        simpa only [mem_closedBall, dist_eq_norm, sub_zero, norm_sub_rev] using hb).trans hrs.le)
    by_cases hwU : w ∈ U <;> simp [hwU, hwK, hzero]

/-- A directional derivative given by integration by parts against smooth tests
commutes with convolution on the inner domain. -/
theorem commute_smooth_test_partial {𝕜 : Type} [RCLike 𝕜] {U : Set ℂ}
    {u v : ℂ → 𝕜} {e : ℂ} (hU : IsOpen U) (hu : LocallyIntegrableOn u U planeArea)
    (hweak : ∀ φ : ℂ → 𝕜, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      (∫ w in U, v w * φ w ∂planeArea) = -(∫ w in U, u w * fderiv ℝ φ w e ∂planeArea))
    (r : Radius) (z : ℂ) (hz : z ∈ innerDomain U r) :
    fderiv ℝ (localSmooth U r u) z e = localSmooth U r v z :=
  commute_from_pairing hU hu (ContinuousLinearMap.apply ℝ 𝕜 e) (fun _ _ => rfl) hweak r z hz

/-- The analogous commutation for the distributional Cauchy–Riemann operator
needs only the equation for that operator. -/
theorem commute_smooth_test_dbar {U : Set ℂ} {u v : ℂ → ℂ} (hU : IsOpen U)
    (hu : LocallyIntegrableOn u U planeArea)
    (hweak : ∀ φ : ℂ → ℂ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      (∫ w in U, v w * φ w ∂planeArea) =
        -(∫ w in U, u w * wirtingerBar (fderiv ℝ φ w 1) (fderiv ℝ φ w Complex.I) ∂planeArea))
    (r : Radius) (z : ℂ) (hz : z ∈ innerDomain U r) :
    wirtingerBar (fderiv ℝ (localSmooth U r u) z 1)
      (fderiv ℝ (localSmooth U r u) z Complex.I) = localSmooth U r v z := by
  let ev (e : ℂ) := ContinuousLinearMap.apply ℝ ℂ e
  let D := (ContinuousLinearMap.mul ℝ ℂ 2⁻¹).comp
    (ev 1 + (ContinuousLinearMap.mul ℝ ℂ Complex.I).comp (ev Complex.I))
  have hDb (A : ℂ →L[ℝ] ℂ) : D A = wirtingerBar (A 1) (A Complex.I) := by
    change 2⁻¹ * (A 1 + Complex.I * A Complex.I) = (_ + _ * _) / 2
    rw [div_eq_mul_inv, mul_comm]
  have hDa (a : ℂ) (A : ℂ →L[ℝ] ℂ) :
      D ((ContinuousLinearMap.mul ℝ ℂ a).comp A) = a * D A := by
    rw [hDb, hDb]
    change (a * A 1 + Complex.I * (a * A Complex.I)) / 2 =
      a * ((A 1 + Complex.I * A Complex.I) / 2)
    ring
  rw [← hDb]
  apply commute_from_pairing hU hu D hDa _ r z hz
  simpa only [hDb] using hweak

theorem tendsto_local_w12_of_commutation {𝕜 : Type} [RCLike 𝕜]
    {U : Set ℂ} {u dx dy : ℂ → 𝕜} (hU : IsOpen U)
    (hu : LocallyL2On U u) (hx : LocallyL2On U dx) (hy : LocallyL2On U dy)
    (hwx : ∀ r z, z ∈ innerDomain U r →
      fderiv ℝ (localSmooth U r u) z 1 = localSmooth U r dx z)
    (hwy : ∀ r z, z ∈ innerDomain U r →
      fderiv ℝ (localSmooth U r u) z Complex.I = localSmooth U r dy z)
    (K : Set ℂ) (hK : IsCompact K) (hKU : K ⊆ U) :
    Tendsto (fun r =>
      eLpNorm (localSmooth U r u - u) 2 (planeArea.restrict K) +
      eLpNorm ((fun z => fderiv ℝ (localSmooth U r u) z 1) - dx) 2 (planeArea.restrict K) +
      eLpNorm ((fun z => fderiv ℝ (localSmooth U r u) z Complex.I) - dy) 2 (planeArea.restrict K))
      smallRadii (𝓝 0) := by
  have hT {v : ℂ → 𝕜} (hv : LocallyL2On U v) :=
    tendsto_local_lp (p := 2) (by norm_num) (by simp) hU hv K hK hKU
  apply (by simpa using ((hT hu).add (hT hx)).add (hT hy) :
    Tendsto (fun r =>
      eLpNorm (localSmooth U r u - u) 2 (planeArea.restrict K) +
      eLpNorm (localSmooth U r dx - dx) 2 (planeArea.restrict K) +
      eLpNorm (localSmooth U r dy - dy) 2 (planeArea.restrict K)) smallRadii (𝓝 0)).congr'
  filter_upwards [eventually_subset_innerDomain hU hK hKU] with r hInt
  have eqD {v : ℂ → 𝕜} {e : ℂ}
      (hw : ∀ z, z ∈ innerDomain U r →
        fderiv ℝ (localSmooth U r u) z e = localSmooth U r v z) :
      (localSmooth U r v - v) =ᵐ[planeArea.restrict K]
        ((fun z => fderiv ℝ (localSmooth U r u) z e) - v) := by
    filter_upwards [ae_restrict_mem hK.measurableSet (μ := planeArea)] with z hz
    simp only [Pi.sub_apply, hw z (hInt hz)]
  rw [eLpNorm_congr_ae (eqD (hwx r)), eLpNorm_congr_ae (eqD (hwy r))]

theorem commute_weak_partial : Specs.YeChenExp.Mollify.commute_weak_partial_type := by
  intro 𝕜 _ U u v e h
  exact commute_smooth_test_partial h.1 h.2.1
    (fun φ hφ hcompact hs => h.2.2.2 φ ⟨hφ, hcompact, hs⟩)

theorem commute_weak_dz : Specs.YeChenExp.Mollify.commute_weak_dz_type := by
  intro U u v h r z hz
  let ev (e : ℂ) := ContinuousLinearMap.apply ℝ ℂ e
  let D := (ContinuousLinearMap.mul ℝ ℂ 2⁻¹).comp
    (ev 1 - (ContinuousLinearMap.mul ℝ ℂ Complex.I).comp (ev Complex.I))
  have hDz (A : ℂ →L[ℝ] ℂ) : D A = wirtinger (A 1) (A Complex.I) := by
    change 2⁻¹ * (A 1 - Complex.I * A Complex.I) = (_ - _ * _) / 2
    rw [div_eq_mul_inv, mul_comm]
  have hDa (a : ℂ) (A : ℂ →L[ℝ] ℂ) :
      D ((ContinuousLinearMap.mul ℝ ℂ a).comp A) = a * D A := by
    rw [hDz, hDz]
    change (a * A 1 - Complex.I * (a * A Complex.I)) / 2 =
      a * ((A 1 - Complex.I * A Complex.I) / 2)
    ring
  change wirtinger _ _ = _
  rw [← hDz]
  apply commute_from_pairing h.1 h.2.1 D hDa _ r z hz
  intro φ hφ hcompact hs
  simp_rw [hDz]
  exact h.2.2.2 φ ⟨hφ, hcompact, hs⟩

theorem commute_weak_dbar : Specs.YeChenExp.Mollify.commute_weak_dbar_type := by
  intro U u v h
  exact commute_smooth_test_dbar h.1 h.2.1
    (fun φ hφ hcompact hs => h.2.2.2 φ ⟨hφ, hcompact, hs⟩)

theorem tendsto_local_w12 : Specs.YeChenExp.Mollify.tendsto_local_w12_type := by
  intro 𝕜 _ U u dx dy h
  obtain ⟨hu, hx, hy, hwx, hwy⟩ := h
  exact tendsto_local_w12_of_commutation hwx.1 hu hx hy
    (commute_weak_partial hwx) (commute_weak_partial hwy)

end YeChenExp.Mollify
