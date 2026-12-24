import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CTruncDrive
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CTruncCompare
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CPoissonMeasure
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Batteries.Tactic.OpenPrivate

noncomputable section

open Set Filter MeasureTheory ProbabilityTheory Metric
open D12Complex (HarmonicOn BiholomorphicPair)
open scoped Topology ENNReal BoundedContinuousFunction

namespace YeChenExp

open Specs.YeChenExp.CTruncDrive
open private chainRadius_mono from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CTruncCompare
open private chain_riemann from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CChainLipschitz

private theorem chainEndTime_nonneg {n : ℕ} {Ω : Fin (n + 1) → Set ℂ}
    (hΩ : IsFiniteDomainChain Ω) : 0 ≤ chainEndTime Ω := by
  have h := chainRadius_mono (hΩ.2 (Fin.last n)) (hΩ.2 0) (hΩ.1 (Fin.zero_le _))
  exact Real.log_nonneg ((le_div_iff₀
    (conformalRadius_pos (chain_riemann (hΩ.2 (Fin.last n))))).mpr (by rw [one_mul]; exact h))

private theorem chainDirectionalLoss_integrate
    {n : ℕ} {Ω : Fin (n + 1) → Set ℂ} {U : ℝ → Set ℂ} {ν : ChainDrivingKernel}
    (hΩ : IsFiniteDomainChain Ω) (hU : IsChainInterpolation Ω U)
    (hν : IsChainDrivingProbability ν) {r : ℝ} (hr : 0 < r)
    (hder : ∀ᵐ K ∂chainTimeMeasure (chainEndTime Ω),
      (∫ ξ : T, chainDirectionalLoss U r K ξ ∂ν K) ≤ -deriv (chainTruncationLoss U r) K) :
    let ω := chainDrivingMeasure (chainEndTime Ω) ν
    let A := fun p : ℝ × T => chainDirectionalLoss U r p.1 p.2
    (∫ p, A p ∂ω) ≤ chainTruncationLoss U r 0 ∧
      ω {p | 1 / 2 < A p} ≤ ENNReal.ofReal (2 * chainTruncationLoss U r 0) := by
  classical
  let J := chainEndTime Ω
  let S := Icc (0 : ℝ) J
  let L := chainTruncationLoss U r
  let A : ℝ × T → ℝ := fun p => chainDirectionalLoss U r p.1 p.2
  let μ := chainTimeMeasure J
  let ω := chainDrivingMeasure J ν
  let : IsMarkovKernel ν := hν
  have : IsFiniteMeasure μ := by dsimp [μ, chainTimeMeasure, Specs.YeChenExp.CChainDef.chainTimeMeasure]; infer_instance
  have : IsFiniteMeasure ω := inferInstanceAs (IsFiniteMeasure (μ.compProd ν))
  let A₀ : ℝ × T → ℝ := (S ×ˢ univ).indicator A
  have hS : MeasurableSet (S ×ˢ (univ : Set T)) := measurableSet_Icc.prod MeasurableSet.univ
  have hA₀ : Measurable A₀ := by
    apply measurable_of_restrict_of_restrict_compl hS
    · let e : ↑(S ×ˢ (univ : Set T)) → S × T :=
        fun p => (⟨p.1.1, p.2.1⟩, p.1.2)
      have he : Measurable e :=
        ((measurable_fst.comp measurable_subtype_coe).subtype_mk).prodMk
          (measurable_snd.comp measurable_subtype_coe)
      have heq : (S ×ˢ (univ : Set T)).domRestrict A₀ =
          (fun p : S × T => chainDirectionalLoss U r p.1 p.2) ∘ e := by
        funext p
        exact indicator_of_mem p.2 A
      rw [heq]
      exact (chainDirectionalLoss_measurable hΩ hU r hr).comp he
    · have hzero : (S ×ˢ (univ : Set T))ᶜ.domRestrict A₀ = fun _ => 0 := by
        funext p
        exact indicator_of_notMem p.2 A
      rw [hzero]
      exact measurable_const
  have hμ : ∀ᵐ K ∂μ, K ∈ S := ae_restrict_mem measurableSet_Icc
  have hω : ∀ᵐ p ∂ω, p.1 ∈ S := Measure.ae_compProd_of_ae_fst ν measurableSet_Icc hμ
  have hAe : A₀ =ᵐ[ω] A := hω.mono fun p hp => indicator_of_mem (show p ∈ S ×ˢ (univ : Set T) from ⟨hp, mem_univ _⟩) A
  have hAb : ∀ p, A₀ p ∈ Icc (0 : ℝ) 1 := by
    intro p
    by_cases hp : p ∈ S ×ˢ (univ : Set T)
    · change (S ×ˢ (univ : Set T)).indicator A p ∈ Icc 0 1
      rw [indicator_of_mem hp]
      exact (chainDirectionalLoss_lowerSemicontinuous hΩ hU r hr p.1 hp.1).1 p.2
    · change (S ×ˢ (univ : Set T)).indicator A p ∈ Icc 0 1
      rw [indicator_of_notMem hp]
      exact ⟨le_rfl, zero_le_one⟩
  have hInt₀ : Integrable A₀ ω :=
    (integrable_const (1 : ℝ)).mono' hA₀.aestronglyMeasurable
      (Eventually.of_forall fun p => by rw [Real.norm_eq_abs, abs_of_nonneg (hAb p).1]; exact (hAb p).2)
  have hInt : Integrable A ω := hInt₀.congr hAe
  have hJ : 0 ≤ J := chainEndTime_nonneg hΩ
  have hac : AbsolutelyContinuousOnInterval L 0 J :=
    (by simpa [uIcc_of_le hJ] using (chainTruncationLoss_antitone_lipschitz hΩ hU hr).2 :
      LipschitzOnWith 1 L (uIcc 0 J)).absolutelyContinuousOnInterval
  have hrestrict : volume.restrict (Ioc 0 J) = μ := by
    exact Measure.restrict_congr_set Ioc_ae_eq_Icc
  have hIntDer : Integrable (fun K => -deriv L K) μ := by
    rw [← hrestrict]
    exact hac.intervalIntegrable_deriv.1.neg
  have hFTC : (∫ K, -deriv L K ∂μ) = L 0 - L J := by
    rw [integral_neg, ← hrestrict, ← intervalIntegral.integral_of_le hJ,
      hac.integral_deriv_eq_sub, neg_sub]
  have hbound : (∫ p, A p ∂ω) ≤ L 0 := by
    calc
      (∫ p, A p ∂ω) = ∫ K, ∫ ξ, A (K, ξ) ∂ν K ∂μ :=
        ProbabilityTheory.integral_compProd hInt
      _ ≤ ∫ K, -deriv L K ∂μ := integral_mono_ae hInt.integral_compProd hIntDer hder
      _ = L 0 - L J := hFTC
      _ ≤ L 0 := sub_le_self _ (chainTruncationLoss_nonneg hU hr ⟨hJ, le_rfl⟩)
  refine ⟨hbound, ?_⟩
  have hnonneg : ∀ᵐ p ∂ω, 0 ≤ A p := hAe.mono fun p hp => hp ▸ (hAb p).1
  have hmarkov := mul_meas_ge_le_lintegral₀ hInt.aemeasurable.ennreal_ofReal
    (ENNReal.ofReal (1 / 2 : ℝ))
  have hsub : {p | 1 / 2 < A p} ⊆
      {p | ENNReal.ofReal (1 / 2 : ℝ) ≤ ENNReal.ofReal (A p)} :=
    fun p hp => ENNReal.ofReal_le_ofReal hp.le
  have hli : (∫⁻ p, ENNReal.ofReal (A p) ∂ω) = ENNReal.ofReal (∫ p, A p ∂ω) :=
    (ofReal_integral_eq_lintegral_ofReal hInt hnonneg).symm
  calc
    ω {p | 1 / 2 < A p} = ENNReal.ofReal 2 *
        (ENNReal.ofReal (1 / 2 : ℝ) * ω {p | 1 / 2 < A p}) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
          norm_num
    _ ≤ ENNReal.ofReal 2 * ENNReal.ofReal (∫ p, A p ∂ω) := by
      gcongr
      rw [← hli]
      exact (mul_le_mul_right (measure_mono hsub) _).trans hmarkov
    _ ≤ ENNReal.ofReal (2 * L 0) := by
      rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
      exact ENNReal.ofReal_le_ofReal (by linarith)

open private step_time step_inner_radius transition_ball_pair transition_image_closure
  from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CTruncCompare
open private chain_transition_data from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CChainLipschitz

private theorem eventually_step_size {J K : ℝ} (hK : K < J) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < h ∧ h ≤ J - K := by
  have hn : ∀ᶠ h : ℝ in 𝓝[>] 0, h < J - K :=
    (gt_mem_nhds (sub_pos.mpr hK)).filter_mono nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin, hn] with h hh hb
  exact ⟨hh, hb.le⟩

private theorem chainInnerTransition_eventually_contains_ball
    {n : ℕ} {Ω : Fin (n + 1) → Set ℂ} {U : ℝ → Set ℂ}
    (hΩ : IsFiniteDomainChain Ω) (hU : IsChainInterpolation Ω U)
    {K : ℝ} (hK : K ∈ Ioo 0 (chainEndTime Ω)) {r : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ball (0 : ℂ) r ⊆
      chainInnerTransitionDomain U K h (Real.exp (-(h ^ 2))) := by
  let s := (r + 1) / 2
  have hrs : r < s := by dsimp [s]; linarith
  have hs1 : s < 1 := by dsimp [s]; linarith
  have hs0 : 0 < s := hr.trans hrs
  have hsd : closedBall (0 : ℂ) s ⊆ unitDisk := fun z hz =>
    mem_ball.mpr ((mem_closedBall.mp hz).trans_lt hs1)
  obtain ⟨C, hC⟩ := chainTransition_displacement hΩ hU _ (isCompact_closedBall 0 s) hsd
  have hKC : K ∈ Icc 0 (chainEndTime Ω) := Ioo_subset_Icc_self hK
  have hmul : ∀ᶠ h : ℝ in 𝓝[>] 0, (C : ℝ) * h < s - r := by
    have hc : ContinuousAt (fun h : ℝ => (C : ℝ) * h) 0 :=
      (continuous_const.mul continuous_id).continuousAt
    exact hc.tendsto.mono_left nhdsWithin_le_nhds (gt_mem_nhds (by simpa using sub_pos.mpr hrs))
  have hexp : ∀ᶠ h : ℝ in 𝓝[>] 0, s < Real.exp (-(h ^ 2)) := by
    have hc : ContinuousAt (fun h : ℝ => Real.exp (-(h ^ 2))) 0 :=
      (Real.continuous_exp.comp (continuous_id.pow 2).neg).continuousAt
    exact hc.tendsto.mono_left nhdsWithin_le_nhds (lt_mem_nhds (by simpa using hs1))
  filter_upwards [eventually_step_size hK.2, hmul, hexp] with h hstep hsmall hradius
  obtain ⟨hh, hJ⟩ := hstep
  have hLC := step_time hKC hh hJ
  have hUK := (hU.2.1 K hKC).1
  have hUL := (hU.2.1 (K+h) hLC).1
  have hsub := hU.1 hKC hLC (le_add_of_nonneg_right hh.le)
  let I := chainTransition U K (K+h)
  obtain ⟨hI, _, _, hI0⟩ := chain_transition_data hUK hUL hsub
  have hp := transition_ball_pair hUK hUL hsub hs1
  have hcl := transition_image_closure hI ⟨hs0, hs1⟩
  have hcontains : ball (0 : ℂ) r ⊆ I '' ball 0 s := by
    apply isPreconnected_ball.subset_of_closure_inter_subset hp.2.1.1
    · exact ⟨0, mem_ball_self hr, ⟨0, mem_ball_self hs0, hI0⟩⟩
    · rintro z ⟨hzcl, hzr⟩
      rw [hcl] at hzcl
      obtain ⟨w, hw, rfl⟩ := hzcl
      have hd := hC K hKC (K+h) hLC (le_add_of_nonneg_right hh.le) w hw
      have hd' : ‖I w - w‖ < s - r := hd.trans_lt (by convert hsmall using 2; ring)
      have hwr : ‖w‖ < s := by
        have hnorm : ‖w‖ ≤ ‖I w‖ + ‖I w - w‖ := by
          simpa only [norm_sub_rev (I w) w] using norm_le_insert (I w) w
        have hi : ‖I w‖ < r := by simpa [mem_ball, dist_zero_right] using hzr
        linarith
      exact mem_image_of_mem I (by simpa [mem_ball, dist_zero_right] using hwr)
  exact hcontains.trans (image_mono (ball_subset_ball hradius.le))

private theorem chainStepMeasure_carried
    {n : ℕ} {Ω : Fin (n + 1) → Set ℂ} {U : ℝ → Set ℂ}
    (hΩ : IsFiniteDomainChain Ω) (hU : IsChainInterpolation Ω U)
    {K h : ℝ} (hK : K ∈ Icc 0 (chainEndTime Ω)) (hh : 0 < h)
    (hJ : h ≤ chainEndTime Ω - K) :
    ∀ᵐ z ∂chainTruncationStepMeasure U K h,
      z ∈ unitDisk ∧ z ∉ chainInnerTransitionDomain U K h (Real.exp (-(h ^ 2))) := by
  let t := Real.exp (-(h ^ 2))
  let σ := (chainInnerTransitionMeasure U K h t : Measure ℂ)
  obtain ⟨hW, hcl, _, hsupport⟩ :=
    chainInnerTransitionGeometry hΩ hU hK hh hJ (step_inner_radius hh)
  have hae : ∀ᵐ z ∂σ, z ∈ σ.support := Measure.support_mem_ae
  apply (withDensity_absolutelyContinuous σ _).ae_le
  filter_upwards [hae] with z hz
  have hf := hsupport hz
  exact ⟨hcl hf.1, by simpa [hW.1.interior_eq] using hf.2⟩

open private chainComponent_eq unitDisk_domain diskGreen_pos planeGreen_nonneg
  from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CTruncBorel
open private green_measurable_of_domain harmonic_sub_on restrict_harmonic
  from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CTruncCompare

local notation "G" => Specs.YeChenExp.Green.planeGreen

private theorem chainRiemannAt {W : Set ℂ} (hW : IsChainDomain W) {a : ℂ} (ha : a ∈ W) :
    IsRiemannComponent W a :=
  isRiemannComponent_of_domain hW.1 hW.2.1 hW.2.2.1 ha

private def greenRegularAt (W : Set ℂ) (a w : ℂ) : ℝ :=
  if w = a then Real.log (conformalRadius W a) else G W a w + Real.log ‖w - a‖

private theorem greenRegularAt_harmonic {W : Set ℂ} (hW : IsChainDomain W)
    {a : ℂ} (ha : a ∈ W) : HarmonicOn W (greenRegularAt W a) := by
  have h := planeGreen_regular_part (chainRiemannAt hW ha)
  rwa [hW.2.1.isPathConnected.isConnected.isPreconnected.connectedComponentIn ha] at h

private theorem greenRegularAt_continuous {W : Set ℂ} (hW : IsChainDomain W)
    {a : ℂ} (ha : a ∈ W) : Continuous (greenRegularAt W a) := by
  apply continuous_iff_continuousAt.mpr
  intro w
  by_cases he : w = a
  · subst w
    exact ((greenRegularAt_harmonic hW ha).2.1.continuousOn a ha).continuousAt (hW.1.mem_nhds ha)
  · have hlog : ContinuousAt (fun z : ℂ => Real.log ‖z-a‖) w := by
      have hc : Continuous (fun z : ℂ => ‖z-a‖) := (continuous_id.sub continuous_const).norm
      change ContinuousAt (Real.log ∘ (fun z : ℂ => ‖z-a‖)) w
      exact ContinuousAt.comp (f := fun z : ℂ => ‖z-a‖) (g := Real.log)
        (Real.continuousAt_log (norm_ne_zero_iff.mpr (sub_ne_zero.mpr he))) hc.continuousAt
    have hg : ContinuousAt (G W a) w := by
      by_cases hw : w ∈ W
      · have hh := planeGreen_harmonic (chainRiemannAt hW ha)
        rw [hW.2.1.isPathConnected.isConnected.isPreconnected.connectedComponentIn ha] at hh
        exact (hh.2.1.continuousOn w ⟨hw, he⟩).continuousAt
          ((hW.1.sdiff isClosed_singleton).mem_nhds ⟨hw, he⟩)
      · have hcomp := hW.2.1.isPathConnected.isConnected.isPreconnected.connectedComponentIn ha
        have hh := planeGreen_boundary (chainRiemannAt hW ha) (b := w) (hcomp.symm ▸ hw)
        change Tendsto (G W a) (𝓝 w) (𝓝 (G W a w))
        rwa [planeGreen_zero (hcomp.symm ▸ hw)]
    apply (hg.add hlog).congr
    filter_upwards [isOpen_compl_singleton.mem_nhds he] with z hz
    simp [greenRegularAt, show z ≠ a from hz]

private theorem chainStep_green_test
    {n : ℕ} {Ω : Fin (n + 1) → Set ℂ} {U : ℝ → Set ℂ}
    (hΩ : IsFiniteDomainChain Ω) (hU : IsChainInterpolation Ω U)
    {K h : ℝ} (hK : K ∈ Icc 0 (chainEndTime Ω)) (hh : 0 < h)
    (hJ : h ≤ chainEndTime Ω - K) {a : ℂ} (ha0 : a ≠ 0)
    (ha : a ∈ chainInnerTransitionDomain U K h (Real.exp (-(h ^ 2)))) :
    let W := chainInnerTransitionDomain U K h (Real.exp (-(h ^ 2)))
    (∫ w, G unitDisk a w / G unitDisk 0 w ∂chainTruncationStepMeasure U K h) =
      (G unitDisk 0 a - G W 0 a) / (h + h ^ 2) := by
  let t := Real.exp (-(h ^ 2))
  let W := chainInnerTransitionDomain U K h t
  let σ := (chainInnerTransitionMeasure U K h t : Measure ℂ)
  obtain ⟨hW, hcl, _, hs⟩ := chainInnerTransitionGeometry hΩ hU hK hh hJ (step_inner_radius hh)
  have hWD : W ⊆ unitDisk := subset_closure.trans hcl
  change IsChainDomain W at hW
  have hsupp : ∀ᵐ w ∂σ, w ∈ σ.support := Measure.support_mem_ae
  have hfront : ∀ᵐ w ∂σ, w ∈ frontier W := hsupp.mono hs
  have hout {w : ℂ} (hw : w ∈ frontier W) : w ∉ W := by
    simpa only [hW.1.interior_eq] using hw.2
  let hR : ℂ → ℝ := fun w => greenRegularAt unitDisk a w - greenRegularAt W a w
  have hRc : Continuous hR :=
    Continuous.sub (greenRegularAt_continuous unitDisk_domain (hWD ha))
      (greenRegularAt_continuous hW ha)
  have hRh : HarmonicOn W hR := harmonic_sub_on
    (restrict_harmonic (greenRegularAt_harmonic unitDisk_domain (hWD ha)) hW.1 hWD)
    (greenRegularAt_harmonic hW ha)
  have hmean := chainInnerTransitionMeasure_harmonic hU hK hh hJ (step_inner_radius hh)
    hRc.continuousOn hRh
  have hboundary : ∀ᵐ w ∂σ, G unitDisk a w = hR w := by
    filter_upwards [hfront] with w hw
    have hw' := hout hw
    have hwa : w ≠ a := fun e => hw' (e.symm ▸ ha)
    have hzero : G W a w = 0 := planeGreen_zero
      (fun he => hw' (connectedComponentIn_subset W a he))
    simp [hR, greenRegularAt, hwa, hzero]
  change a ∈ W at ha
  have h0mean : hR 0 = G unitDisk 0 a - G W 0 a := by
    have heD := planeGreen_symm (chain_riemann unitDisk_domain)
      (chainComponent_eq unitDisk_domain ▸ hWD ha)
    have heW := planeGreen_symm (chain_riemann hW) (chainComponent_eq hW ▸ ha)
    simp [hR, greenRegularAt, Ne.symm ha0, ← heD, ← heW]
  have hp : 0 < h + h ^ 2 := by positivity
  have hd : Measurable (fun z => ENNReal.ofReal (G unitDisk 0 z / (h + h ^ 2))) :=
    ((green_measurable_of_domain unitDisk_domain).div_const _).ennreal_ofReal
  change (∫ w, G unitDisk a w / G unitDisk 0 w
    ∂σ.withDensity (fun z => ENNReal.ofReal (G unitDisk 0 z / (h + h ^ 2)))) = _
  rw [integral_withDensity_eq_integral_toReal_smul hd
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have he : ∀ᵐ w ∂σ, (ENNReal.ofReal (G unitDisk 0 w / (h + h ^ 2))).toReal •
      (G unitDisk a w / G unitDisk 0 w) = G unitDisk a w / (h + h ^ 2) := by
    filter_upwards [hfront] with w hw
    have hw0 : w ≠ 0 := fun he => hout hw (he.symm ▸ hW.2.2.2)
    have hg := (diskGreen_pos (hcl hw.1) hw0).ne'
    rw [ENNReal.toReal_ofReal (div_nonneg (planeGreen_nonneg unitDisk_domain w) hp.le), smul_eq_mul]
    field_simp
  rw [integral_congr_ae he, integral_div, integral_congr_ae hboundary, hmean, h0mean]

open private chain_pair chain_inverse_zero disk_zero from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CChainLipschitz
open private ball_simplyConnected from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Green

private theorem chainStep_centeredGreen
    {n : ℕ} {Ω : Fin (n + 1) → Set ℂ} {U : ℝ → Set ℂ}
    (hΩ : IsFiniteDomainChain Ω) (hU : IsChainInterpolation Ω U)
    {K h : ℝ} (hK : K ∈ Icc 0 (chainEndTime Ω)) (hh : 0 < h)
    (hJ : h ≤ chainEndTime Ω - K) {a : ℂ} (ha0 : a ≠ 0)
    (ha : a ∈ chainInnerTransitionDomain U K h (Real.exp (-(h ^ 2)))) :
    let y := chainInverseChart U K a
    y ∈ U (K+h) ∧ y ≠ 0 ∧
      G unitDisk 0 a = G (U K) 0 y ∧
      G (chainInnerTransitionDomain U K h (Real.exp (-(h ^ 2)))) 0 a =
        G (U (K+h)) 0 y - h ^ 2 := by
  let t := Real.exp (-(h ^ 2))
  let W := chainInnerTransitionDomain U K h t
  let L := K+h
  let I := chainTransition U K L
  let y := chainInverseChart U K a
  have ht := step_inner_radius hh
  have hL := step_time hK hh hJ
  have hUK := (hU.2.1 K hK).1
  have hUL := (hU.2.1 L hL).1
  have hsub := hU.1 hK hL (le_add_of_nonneg_right hh.le)
  obtain ⟨hW, hcl, _, _⟩ := chainInnerTransitionGeometry hΩ hU hK hh hJ ht
  have haD := hcl (subset_closure ha)
  have hBK := chain_pair hUK
  have hBL := chain_pair hUL
  have h0K := chain_inverse_zero hUK
  have h0L := chain_inverse_zero hUL
  obtain ⟨w, hw, hwI⟩ := ha
  have hwD : w ∈ unitDisk := ball_subset_ball ht.2.le hw
  have hwy : chainInverseChart U L w = y := by
    change chainInverseChart U L w = chainInverseChart U K a
    rw [← hwI]
    exact (hBK.2.2.2.2.2 (hsub (hBL.2.2.1 hwD))).symm
  have hyL : y ∈ U L := hwy ▸ hBL.2.2.1 hwD
  have hyK : y ∈ U K := hsub hyL
  have hy0 : y ≠ 0 := fun he => ha0 (by rw [← hBK.2.2.2.2.1 haD, show chainInverseChart U K a = y from rfl, he, chainChart_zero])
  have hwa : w ≠ 0 := fun he => hy0 (hwy ▸ (he ▸ h0L))
  have heK : G (U K) 0 y = -Real.log ‖a‖ := by
    have hc := chainComponent_eq hUK
    rw [planeGreen_eq_riemann (ψ := chainInverseChart U K) (φ := chainChart U K)
      (chain_riemann hUK) (hc.symm ▸ hBK) h0K (hc.symm ▸ hyK) hy0]
    rw [show chainChart U K y = a from hBK.2.2.2.2.1 haD]
  have heL : G (U L) 0 y = -Real.log ‖w‖ := by
    have hc := chainComponent_eq hUL
    rw [planeGreen_eq_riemann (ψ := chainInverseChart U L) (φ := chainChart U L)
      (chain_riemann hUL) (hc.symm ▸ hBL) h0L (hc.symm ▸ hyL) hy0]
    rw [← hwy, hBL.2.2.2.2.1 hwD]
  refine ⟨hyL, hy0, ?_, ?_⟩
  · rw [heK, planeGreen_unitDisk disk_zero haD]
    simp
  · change G W 0 a = G (U L) 0 y - h ^ 2
    change IsChainDomain W at hW
    have hB : IsChainDomain (ball (0 : ℂ) t) := by
      refine ⟨isOpen_ball, ball_simplyConnected 0 ht.1, ?_, mem_ball_self ht.1⟩
      intro he
      exact unitDisk_domain.2.2.1
        (eq_univ_of_univ_subset (he ▸ ball_subset_ball ht.2.le))
    have hp := transition_ball_pair hUK hUL hsub ht.2
    have hI0 : I 0 = 0 := by
      change chainChart U K (chainInverseChart U L 0) = 0
      rw [h0L, chainChart_zero]
    have hIso : D12Complex.IsBiholomorphism (connectedComponentIn (ball 0 t) 0)
        (connectedComponentIn W (I 0)) I := by
      rw [hI0, chainComponent_eq hB, chainComponent_eq hW]
      exact ⟨_, hp⟩
    have hRW : IsRiemannComponent W (I 0) := hI0.symm ▸ chain_riemann hW
    have hg := planeGreen_biholomorphic (chain_riemann hB) hRW hIso
      ((chainComponent_eq hB).symm ▸ hw)
    change I w = a at hwI
    rw [hI0, hwI] at hg
    have hd := planeGreen_disk (c := 0) (a := 0) ht.1 (mem_ball_self ht.1) hw
    change G (ball 0 t) 0 w = _ at hd
    rw [hg, hd, heL]
    simp only [sub_self, zero_div, sub_zero, star_zero, zero_mul, div_one, norm_div,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht.1,
      Real.log_div (norm_ne_zero_iff.mpr hwa) ht.1.ne', Real.log_exp]
    ring

private theorem logSlope_continuousAt {x : ℝ} (hx : 0 < x) :
    ContinuousAt (dslope Real.log 1) x := by
  rcases eq_or_ne x 1 with rfl | he
  · exact continuousAt_dslope_same.mpr (Real.differentiableAt_log one_ne_zero)
  · exact (continuousAt_dslope_of_ne he).mpr (Real.continuousAt_log hx.ne')

private theorem logSlope_one : dslope Real.log 1 1 = 1 := by
  rw [dslope_same, (Real.hasDerivAt_log one_ne_zero).deriv, inv_one]

private theorem logSlope_mul {x : ℝ} :
    dslope Real.log 1 x * (x - 1) = Real.log x := by
  rcases eq_or_ne x 1 with rfl | he
  · simp
  · rw [dslope_of_ne _ he, slope_def_field, Real.log_one, sub_zero,
      div_mul_cancel₀ _ (sub_ne_zero.mpr he)]

private theorem mobius_normSq_identity (a w : ℂ) :
    ‖1 - star a * w‖ ^ 2 - ‖w-a‖ ^ 2 = (1 - ‖w‖ ^ 2) * (1 - ‖a‖ ^ 2) := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.one_re, Complex.one_im, Complex.mul_re, Complex.mul_im, Complex.star_def,
    Complex.conj_re, Complex.conj_im]
  ring

private theorem green_test_continuous_extension {a : ℂ} (ha : a ∈ unitDisk)
    {r : ℝ} (hr : ‖a‖ < r) (hr1 : r < 1) :
    ∃ f : ℂ →ᵇ ℝ, (∀ w ∈ unitDisk, r ≤ ‖w‖ → f w = G unitDisk a w / G unitDisk 0 w) ∧
      ∀ ξ : T, f ξ.val = chainPoissonKernel a ξ.val := by
  let C := {w : ℂ | r ≤ ‖w‖} ∩ closedBall (0 : ℂ) 1
  have hCc : IsCompact C := (isCompact_closedBall _ _).of_isClosed_subset
    ((isClosed_le continuous_const continuous_norm).inter isClosed_closedBall) inter_subset_right
  let p : ℂ → ℝ := fun w => (1 - ‖a‖^2) / ‖1 - star a * w‖^2
  let s : ℂ → ℝ := fun w => ‖w‖^2
  let q : ℂ → ℝ := fun w => 1 - (1 - s w) * p w
  have ha1 : ‖a‖ < 1 := by simpa [unitDisk, Specs.YeChenExp.Base.unitDisk, Specs.YeChenExp.Base.disk,
    mem_ball, dist_zero_right] using ha
  have hden (w : ℂ) (hw : w ∈ C) : 1 - star a * w ≠ 0 := by
    have hw1 : ‖w‖ ≤ 1 := by simpa [mem_closedBall, dist_zero_right] using hw.2
    intro he
    have heq := congrArg norm (sub_eq_zero.mp he)
    rw [norm_one, norm_mul, norm_star] at heq
    have hm := mul_le_mul_of_nonneg_left hw1 (norm_nonneg a)
    linarith
  have hq (w : ℂ) (hw : w ∈ C) : q w = ‖(w-a) / (1 - star a*w)‖^2 := by
    have hd := pow_ne_zero 2 (norm_ne_zero_iff.mpr (hden w hw))
    rw [norm_div, div_pow]
    change 1 - (1 - ‖w‖^2) * ((1-‖a‖^2) / ‖1-star a*w‖^2) =
      ‖w-a‖^2 / ‖1-star a*w‖^2
    have he := mobius_normSq_identity a w
    rw [← mul_div_assoc, ← he]
    rw [sub_div, div_self hd]
    ring
  have hwne (w : ℂ) (hw : w ∈ C) : w ≠ a := fun he => (not_le_of_gt hr) (he ▸ hw.1)
  have hspos (w : ℂ) (hw : w ∈ C) : 0 < s w :=
    pow_pos ((norm_nonneg a).trans_lt (hr.trans_le hw.1)) _
  have hqpos (w : ℂ) (hw : w ∈ C) : 0 < q w := by
    rw [hq w hw]
    exact pow_pos (norm_pos_iff.mpr (div_ne_zero (sub_ne_zero.mpr (hwne w hw)) (hden w hw))) _
  have hcP : ContinuousOn p C := continuousOn_const.div
    ((continuous_const.sub (continuous_const.mul continuous_id)).norm.pow 2).continuousOn
    (fun w hw => pow_ne_zero 2 (norm_ne_zero_iff.mpr (hden w hw)))
  have hcS : Continuous s := continuous_norm.pow 2
  have hcQ : ContinuousOn q C :=
    continuousOn_const.sub ((continuousOn_const.sub hcS.continuousOn).mul hcP)
  have hlogS_ne (w : ℂ) (hw : w ∈ C) : dslope Real.log 1 (s w) ≠ 0 := by
    by_cases he : s w = 1
    · rw [he, logSlope_one]; exact one_ne_zero
    · intro hz
      have h := logSlope_mul (x := s w)
      rw [hz, zero_mul] at h
      exact Real.log_ne_zero_of_pos_of_ne_one (hspos w hw) he h.symm
  let F : ℂ → ℝ := fun w => p w * dslope Real.log 1 (q w) / dslope Real.log 1 (s w)
  have hF : ContinuousOn F C := by
    refine (hcP.mul (fun w hw => (logSlope_continuousAt (hqpos w hw)).comp_continuousWithinAt (hcQ w hw))).div
      (fun w hw => (logSlope_continuousAt (hspos w hw)).comp_continuousWithinAt (hcS.continuousWithinAt)) hlogS_ne
  obtain ⟨M, hM⟩ := hCc.exists_bound_of_continuousOn hF
  let fC : C(C, ℝ) := ⟨_, hF.domRestrict⟩
  have hM0 : 0 ≤ M := by
    have h1 : (1 : ℂ) ∈ C := ⟨by simpa using hr1.le, by simp [mem_closedBall, dist_zero_right]⟩
    exact (norm_nonneg _).trans (hM 1 h1)
  obtain ⟨f, hf, hfe⟩ := fC.exists_restrict_eq_forall_mem_of_closed
    (t := Icc (-M) M) (fun w => abs_le.mp (Real.norm_eq_abs _ ▸ hM w w.2))
    ⟨0, neg_nonpos.mpr hM0, hM0⟩ hCc.isClosed
  let fB : ℂ →ᵇ ℝ := BoundedContinuousFunction.mkOfBound f (2*M) fun x y => by
    rw [Real.dist_eq, abs_le]
    have hx := hf x
    have hy := hf y
    constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
  have hEF (w : ℂ) (hw : w ∈ C) : fB w = F w :=
    congrArg (fun g : C(C, ℝ) => g ⟨w, hw⟩) hfe
  refine ⟨fB, ?_, ?_⟩
  · intro w hw hrw
    have hwC : w ∈ C := ⟨hrw, ball_subset_closedBall hw⟩
    have hw1 : ‖w‖ < 1 := by
      simpa [unitDisk, Specs.YeChenExp.Base.unitDisk, Specs.YeChenExp.Base.disk,
        mem_ball, dist_zero_right] using hw
    have hs1 : s w < 1 := by dsimp [s]; nlinarith [norm_nonneg w]
    have hlogS := Real.log_ne_zero_of_pos_of_ne_one (hspos w hwC) hs1.ne
    have hlogs : dslope Real.log 1 (s w) * (s w - 1) = Real.log (s w) := logSlope_mul
    have hlogq : dslope Real.log 1 (q w) * (q w - 1) = Real.log (q w) := logSlope_mul
    rw [hEF w hwC, planeGreen_unitDisk ha hw, planeGreen_unitDisk disk_zero hw]
    simp only [sub_zero, star_zero, zero_mul, div_one]
    have hquot : Real.log (q w) / Real.log (s w) =
        -Real.log ‖(w-a) / (1 - star a*w)‖ / -Real.log ‖w‖ := by
      rw [hq w hwC, show s w = ‖w‖^2 from rfl, Real.log_pow, Real.log_pow, neg_div_neg_eq]
      exact mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)
    rw [← hquot]
    apply (div_eq_div_iff (hlogS_ne w hwC) hlogS).mpr
    rw [← hlogs, ← hlogq]
    have hie : q w - 1 = (s w - 1) * p w := by dsimp [q]; ring
    rw [hie]
    ring
  · intro ξ
    have hn : ‖(ξ : ℂ)‖ = 1 := mem_sphere_zero_iff_norm.mp ξ.2
    have hw : ξ.val ∈ C := ⟨by change r ≤ ‖ξ.val‖; rw [hn]; exact hr1.le, sphere_subset_closedBall ξ.2⟩
    have hs : s ξ = 1 := by simp [s, hn]
    have hq1 : q ξ = 1 := by simp [q, hs]
    rw [hEF _ hw]
    change p ξ * dslope Real.log 1 (q ξ) / dslope Real.log 1 (s ξ) = _
    rw [hq1, hs, logSlope_one, mul_one, div_one]
    have hnorm : ‖1 - star a * ξ.val‖ = ‖ξ.val - a‖ := by
      have hh : 0 ≤ ‖1 - star a * ξ.val‖ := norm_nonneg _
      have he := mobius_normSq_identity a ξ.val
      rw [hn] at he
      nlinarith [norm_nonneg (ξ.val-a)]
    change (1 - ‖a‖^2) / ‖1 - star a * ξ.val‖^2 = (1 - ‖a‖^2) / ‖ξ.val-a‖^2
    rw [hnorm]

private theorem chainStep_green_test_tendsto
    {n : ℕ} {Ω : Fin (n + 1) → Set ℂ} {U : ℝ → Set ℂ} {ν : ChainDrivingKernel}
    (hΩ : IsFiniteDomainChain Ω) (hU : IsChainInterpolation Ω U)
    {K : ℝ} (hK : K ∈ Ioo 0 (chainEndTime Ω))
    (hv : ∀ A B : ℝ, 0 ≤ A → A < B → B ≤ chainEndTime Ω → K ∈ Ioo A B →
      ∀ y ∈ U B, y ≠ 0 →
        HasDerivAt (fun t => G (U t) 0 y)
          (-(∫ ξ : T, chainPoissonKernel (chainChart U K y) ξ.val ∂ν K)) K)
    {a : ℂ} (ha : a ∈ unitDisk) (ha0 : a ≠ 0) :
    Tendsto (fun h => ∫ w, G unitDisk a w / G unitDisk 0 w ∂chainTruncationStepMeasure U K h)
      (𝓝[>] 0) (𝓝 (∫ ξ : T, chainPoissonKernel a ξ.val ∂ν K)) := by
  let J := chainEndTime Ω
  let y := chainInverseChart U K a
  let I := ∫ ξ : T, chainPoissonKernel a ξ.val ∂ν K
  let F := fun t => G (U t) 0 y
  have hKc : K ∈ Icc 0 J := Ioo_subset_Icc_self hK
  have hUK := (hU.2.1 K hKc).1
  have hn : ‖a‖ < 1 := by
    change a ∈ ball (0 : ℂ) 1 at ha
    simpa [mem_ball, dist_zero_right] using ha
  let r := (1+‖a‖)/2
  have hr : 0 < r := by dsimp [r]; linarith [norm_nonneg a]
  have hr1 : r < 1 := by dsimp [r]; linarith
  have har : a ∈ ball (0 : ℂ) r := by rw [mem_ball, dist_zero_right]; dsimp [r]; linarith
  have hmem := (chainInnerTransition_eventually_contains_ball hΩ hU hK hr hr1).mono
    (fun h hh => hh har)
  obtain ⟨b, hb, hba⟩ := ((eventually_step_size hK.2).and hmem).exists
  obtain ⟨hy, hy0, _, _⟩ := chainStep_centeredGreen hΩ hU hKc hb.1 hb.2 ha0 hba
  have hd : HasDerivAt F (-I) K := by
    have he : chainChart U K y = a := (chain_pair hUK).2.2.2.2.1 ha
    simpa only [he] using hv 0 (K+b) le_rfl (by linarith [hK.1, hb.1])
      (by linarith [hb.2]) ⟨hK.1, by linarith [hb.1]⟩ y hy hy0
  have ht : Tendsto (fun h : ℝ => (F K - F (K+h))/h) (𝓝[>] 0) (𝓝 I) := by
    convert hd.tendsto_slope_zero_right.neg using 1
    · ext h
      simp only [smul_eq_mul, div_eq_inv_mul]
      ring
    · simp
  have hz : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hl := (ht.add hz).div (tendsto_const_nhds.add hz) (by norm_num : 1 + (0 : ℝ) ≠ 0)
  change Tendsto (fun h : ℝ => ((F K - F (K+h))/h + h) / (1+h))
    (𝓝[>] 0) (𝓝 ((I+0)/(1+0))) at hl
  have hl' : Tendsto (fun h : ℝ => ((F K - F (K+h))/h + h) / (1+h))
      (𝓝[>] 0) (𝓝 I) := by simpa only [add_zero, div_one] using hl
  apply hl'.congr'
  filter_upwards [eventually_step_size hK.2, hmem] with h hh ha'
  obtain ⟨_, _, hk, hl⟩ := chainStep_centeredGreen hΩ hU hKc hh.1 hh.2 ha0 ha'
  rw [chainStep_green_test hΩ hU hKc hh.1 hh.2 ha0 ha', hk, hl]
  change ((F K - F (K+h))/h + h) / (1+h) = (F K - (F (K+h)-h^2))/(h+h^2)
  have hp : 0 < h + h^2 := by nlinarith [hh.1, sq_nonneg h]
  have hp' : 0 < 1+h := by linarith [hh.1]
  field_simp [hh.1.ne', hp.ne', hp'.ne']
  ring

private abbrev ClosedUnitDisk := closedBall (0 : ℂ) 1

private def closedDiskProbability (μ : Measure ℂ) : ProbabilityMeasure ClosedUnitDisk :=
  if h : μ ClosedUnitDisk = 1 then
    ⟨μ.comap Subtype.val, ⟨by
      rw [comap_subtype_coe_apply isClosed_closedBall.measurableSet μ univ,
        Set.image_univ, Subtype.range_coe]
      exact h⟩⟩
  else
    ⟨Measure.dirac ⟨0, mem_closedBall_self zero_le_one⟩, inferInstance⟩

private theorem closedDiskProbability_map (μ : Measure ℂ) [IsProbabilityMeasure μ]
    (h : ∀ᵐ z ∂μ, z ∈ ClosedUnitDisk) :
    (closedDiskProbability μ : Measure ClosedUnitDisk).map Subtype.val = μ := by
  have he := Measure.restrict_eq_self_of_ae_mem h
  have hmass : μ ClosedUnitDisk = 1 := by
    rw [← Measure.restrict_apply_univ, he, measure_univ]
  have hp : closedDiskProbability μ = ⟨μ.comap Subtype.val, ⟨by
    rw [comap_subtype_coe_apply isClosed_closedBall.measurableSet μ univ, Set.image_univ, Subtype.range_coe]
    exact hmass⟩⟩ := by
    unfold closedDiskProbability
    exact dite_eq_left hmass
  rw [hp]
  exact (map_comap_subtype_coe isClosed_closedBall.measurableSet μ).trans he

private theorem measure_ball_zero_of_ae_outside {μ : Measure ℂ} {r : ℝ}
    (h : ∀ᵐ w ∂μ, w ∉ ball (0 : ℂ) r) : μ (ball (0 : ℂ) r) = 0 :=
  measure_eq_zero_iff_ae_notMem.mpr h

/-- The weighted measures on the inner transition boundaries converge weakly to the driver. -/
theorem chainTruncationStepMeasure_tendsto : chainTruncationStepMeasure_tendsto_type := by
  intro n Ω U ν hΩ hU hν K hK hv f
  let : CompactSpace ClosedUnitDisk := isCompact_iff_compactSpace.mp (isCompact_closedBall 0 1)
  let : IsMarkovKernel ν := hν.1
  let J := chainEndTime Ω
  let l := 𝓝[>] (0 : ℝ)
  let μ := fun h => chainTruncationStepMeasure U K h
  let P := fun h => closedDiskProbability (μ h)
  let c : ClosedUnitDisk → ℂ := Subtype.val
  have hcm : MeasurableEmbedding c := MeasurableEmbedding.subtype_coe isClosed_closedBall.measurableSet
  have hKc : K ∈ Icc 0 J := Ioo_subset_Icc_self hK
  have hmass : ∀ᶠ h in l, (P h : Measure ClosedUnitDisk).map c = μ h := by
    filter_upwards [eventually_step_size hK.2] with h hh
    have := chainTruncationStepMeasure_probability hΩ hU hKc hh.1 hh.2
    exact closedDiskProbability_map (μ h)
      ((chainStepMeasure_carried hΩ hU hKc hh.1 hh.2).mono fun w hw => ball_subset_closedBall hw.1)
  have hzero (r : ℝ) (hr : 0 < r) (hr1 : r < 1) :
      ∀ᶠ h in l, μ h (ball 0 r) = 0 := by
    filter_upwards [eventually_step_size hK.2,
      chainInnerTransition_eventually_contains_ball hΩ hU hK hr hr1] with h hh hW
    exact measure_ball_zero_of_ae_outside
      ((chainStepMeasure_carried hΩ hU hKc hh.1 hh.2).mono fun _ hw hh => hw.2 (hW hh))
  rw [tendsto_iff_ultrafilter]
  intro u hu
  obtain ⟨limitMeasure, hlimitMeasure⟩ := (weak_ultralimit_existsUnique u P).exists
  let m : Measure ℂ := (limitMeasure : Measure ClosedUnitDisk).map c
  have : IsProbabilityMeasure m := inferInstanceAs (IsProbabilityMeasure ((limitMeasure : Measure ClosedUnitDisk).map c))
  have htest (g : ℂ →ᵇ ℝ) :
      Tendsto (fun h => ∫ w, g w ∂μ h) u.toFilter (𝓝 (∫ w, g w ∂m)) := by
    let g' := g.compContinuous ⟨c, continuous_subtype_val⟩
    have hh := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hlimitMeasure) g'
    have he : (∫ x, g' x ∂(limitMeasure : Measure ClosedUnitDisk)) = ∫ w, g w ∂m :=
      (hcm.integral_map g).symm
    rw [he] at hh
    apply hh.congr'
    filter_upwards [hmass.filter_mono hu] with h hhm
    change (∫ x, g (c x) ∂(P h : Measure ClosedUnitDisk)) = _
    rw [← hhm, hcm.integral_map]
  have hsupp : ∀ᵐ z ∂m, z ∈ T := by
    change ∀ᵐ z ∂(limitMeasure : Measure ClosedUnitDisk).map c, z ∈ T
    apply (ae_map_iff (p := fun z : ℂ => z ∈ T) hcm.measurable.aemeasurable
      (show MeasurableSet T from isClosed_sphere.measurableSet)).mpr
    have hae : ∀ᵐ x ∂(limitMeasure : Measure ClosedUnitDisk), x ∈ (limitMeasure : Measure ClosedUnitDisk).support :=
      Measure.support_mem_ae
    filter_upwards [hae] with x hx
    have hxle : ‖c x‖ ≤ 1 := by
      have hdist : dist (c x) 0 ≤ 1 := mem_closedBall.mp x.2
      rwa [dist_zero_right] at hdist
    apply mem_sphere_zero_iff_norm.mpr (hxle.antisymm _)
    by_contra! hlt
    let r := (‖c x‖ + 1) / 2
    have hr : 0 < r := by dsimp [r]; linarith [norm_nonneg (c x)]
    have hr1 : r < 1 := by dsimp [r]; linarith
    let V := c ⁻¹' ball 0 r
    have hVo : IsOpen V := isOpen_ball.preimage continuous_subtype_val
    have hxV : x ∈ V := by
      change c x ∈ ball 0 r
      rw [mem_ball, dist_zero_right]
      dsimp [r]
      linarith
    have hmV := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hlimitMeasure hVo
    have hzV : ∀ᶠ h in u.toFilter, (P h : Measure ClosedUnitDisk) V = 0 := by
      filter_upwards [(hmass.and (hzero r hr hr1)).filter_mono hu] with h hh
      rw [← Measure.map_apply hcm.measurable isOpen_ball.measurableSet, hh.1, hh.2]
    rw [Filter.liminf_congr hzV, liminf_const] at hmV
    exact (not_lt_of_ge hmV) ((Measure.mem_support_iff_forall x).mp hx V (hVo.mem_nhds hxV))
  let η : Measure T := m.comap Subtype.val
  have hTm : MeasurableEmbedding ((↑) : T → ℂ) :=
    MeasurableEmbedding.subtype_coe isClosed_sphere.measurableSet
  have hmη : η.map Subtype.val = m :=
    (map_comap_subtype_coe isClosed_sphere.measurableSet m).trans (Measure.restrict_eq_self_of_ae_mem hsupp)
  have : IsProbabilityMeasure η :=
    (Measure.isProbabilityMeasure_map_iff hTm.measurable.aemeasurable).mp
      (show IsProbabilityMeasure (η.map Subtype.val) from hmη.symm ▸ inferInstanceAs (IsProbabilityMeasure m))
  have heq (a : ℂ) (ha : a ∈ unitDisk) :
      (∫ ξ : T, chainPoissonKernel a ξ.val ∂η) = ∫ ξ : T, chainPoissonKernel a ξ.val ∂ν K := by
    by_cases ha0 : a = 0
    · subst a
      have hz : ∀ ξ : T, chainPoissonKernel 0 ξ.val = 1 := chainPoissonKernel_zero
      simp [hz]
    · have hna : ‖a‖ < 1 := by
        change a ∈ ball (0 : ℂ) 1 at ha
        simpa [mem_ball, dist_zero_right] using ha
      let r := (‖a‖ + 1) / 2
      have har : ‖a‖ < r := by dsimp [r]; linarith
      have hr : 0 < r := (norm_nonneg _).trans_lt har
      have hr1 : r < 1 := by dsimp [r]; linarith
      obtain ⟨g, hg, hgc⟩ := green_test_continuous_extension ha har hr1
      have he : (∫ w, g w ∂m) = ∫ ξ : T, chainPoissonKernel a ξ.val ∂η := by
        rw [← hmη, hTm.integral_map]
        simp only [hgc]
      have hlim := (chainStep_green_test_tendsto hΩ hU hK hv ha ha0).mono_left hu
      have hgLim := htest g
      rw [he] at hgLim
      apply tendsto_nhds_unique (hgLim.congr' ?_) hlim
      filter_upwards [(eventually_step_size hK.2).and
          (chainInnerTransition_eventually_contains_ball hΩ hU hK hr hr1) |>.filter_mono hu] with h hh
      apply integral_congr_ae
      filter_upwards [chainStepMeasure_carried hΩ hU hKc hh.1.1 hh.1.2] with w hw
      apply hg w hw.1
      exact le_of_not_gt (fun hlt => hw.2 (hh.2 (mem_ball.mpr (by simpa [dist_zero_right] using hlt))))
  have huniq : η = ν K := @poisson_measure_unique η (ν K)
    (inferInstanceAs (IsFiniteMeasure η)) (inferInstanceAs (IsFiniteMeasure (ν K))) heq
  have hf : (∫ w, f w ∂m) = ∫ ξ : T, f ξ.val ∂ν K := by
    rw [← hmη, huniq, hTm.integral_map]
  rw [← hf]
  exact htest f

private theorem closedSet_lsc_extend {X : Type*} [TopologicalSpace X]
    {C : Set X} [DecidablePred (· ∈ C)] (hC : IsClosed C) {g : X → ℝ} {b : ℝ} (hg : LowerSemicontinuousOn g C)
    (hb : ∀ x ∈ C, g x ≤ b) :
    LowerSemicontinuous (fun x => if x ∈ C then g x else b) := by
  classical
  rw [lowerSemicontinuous_iff_isOpen_preimage]
  intro t
  by_cases ht : t < b
  · obtain ⟨V, hV, he⟩ := lowerSemicontinuousOn_iff_preimage_Ioi.mp hg t
    have heq : (fun x => if x ∈ C then g x else b) ⁻¹' Ioi t = Cᶜ ∪ V := by
      ext x
      by_cases hx : x ∈ C
      · have h := Set.ext_iff.mp he x
        simpa [hx] using h
      · simp [hx, ht]
    rw [heq]
    exact hC.isOpen_compl.union hV
  · have heq : (fun x => if x ∈ C then g x else b) ⁻¹' Ioi t = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      change t < (if x ∈ C then g x else b) at hx
      split at hx
      · exact ht (hx.trans_le (hb x ‹x ∈ C›))
      · exact ht hx
    rw [heq]
    exact isOpen_empty

private theorem lintegral_lsc_le_liminf {ι X : Type*} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] {l : Filter ι} [l.IsCountablyGenerated] {P : ι → ProbabilityMeasure X}
    {Q : ProbabilityMeasure X} (h : Tendsto P l (𝓝 Q)) {g : X → ℝ}
    (hg : LowerSemicontinuous g) (hg0 : ∀ x, 0 ≤ g x) :
    (∫⁻ x, ENNReal.ofReal (g x) ∂(Q : Measure X)) ≤
      l.liminf (fun i => ∫⁻ x, ENNReal.ofReal (g x) ∂(P i : Measure X)) := by
  let tail (μ : Measure X) (t : ℝ) := μ {x | t < g x}
  have htail (μ : Measure X) : Measurable (tail μ) :=
    (show Antitone (tail μ) from fun _ _ hab => measure_mono (fun _ hx => hab.trans_lt hx)).measurable
  have hcake (μ : Measure X) :
      (∫⁻ x, ENNReal.ofReal (g x) ∂μ) = ∫⁻ t in Ioi 0, tail μ t :=
    lintegral_eq_lintegral_meas_lt μ (Eventually.of_forall hg0) hg.measurable.aemeasurable
  simp_rw [hcake]
  exact (lintegral_mono fun t => ProbabilityMeasure.le_liminf_measure_open_of_tendsto h
    (hg.isOpen_preimage t)).trans (lintegral_liminf_le fun i => htail (P i : Measure X))

private def probabilityOrDirac (μ : Measure ℂ) : ProbabilityMeasure ℂ := by
  classical
  exact if h : IsProbabilityMeasure μ then ⟨μ, h⟩ else ⟨Measure.dirac 0, inferInstance⟩

private theorem probabilityOrDirac_eq (μ : Measure ℂ) [IsProbabilityMeasure μ] :
    (probabilityOrDirac μ : Measure ℂ) = μ := by
  simp [probabilityOrDirac, show IsProbabilityMeasure μ from inferInstance]

/-- The driving average of the directional loss is bounded by the rate of loss decrease. -/
theorem chainDirectionalLoss_deriv_bound : chainDirectionalLoss_deriv_bound_type := by
  classical
  intro n Ω U ν hΩ hU hν r hr
  let J := chainEndTime Ω
  let L := chainTruncationLoss U r
  let time := chainTimeMeasure J
  have hJ : 0 ≤ J := chainEndTime_nonneg hΩ
  have hac : AbsolutelyContinuousOnInterval L 0 J :=
    (by simpa [uIcc_of_le hJ] using (chainTruncationLoss_antitone_lipschitz hΩ hU hr).2 :
      LipschitzOnWith 1 L (uIcc 0 J)).absolutelyContinuousOnInterval
  have hKae : ∀ᵐ K ∂time, K ∈ Ioo 0 J := by
    have he : volume.restrict (Ioo 0 J) = time := Measure.restrict_congr_set Ioo_ae_eq_Icc
    rw [← he]
    exact ae_restrict_mem measurableSet_Ioo
  have hdiff : ∀ᵐ K ∂time, DifferentiableAt ℝ L K := by
    have he := hac.ae_differentiableAt
    rw [uIcc_of_le hJ] at he
    exact (ae_restrict_iff' measurableSet_Icc).mpr he
  have hv := hν.2.2.2
  filter_upwards [hKae, hdiff, hv] with K hK hd hvK
  refine ⟨hd, ?_⟩
  have hKc : K ∈ Icc 0 J := Ioo_subset_Icc_self hK
  have hv0 : ∀ A B : ℝ, 0 ≤ A → A < B → B ≤ J → K ∈ Ioo A B →
      ∀ y ∈ U B, y ≠ 0 →
        HasDerivAt (fun t => G (U t) 0 y)
          (-(∫ ξ : T, chainPoissonKernel (chainChart U K y) ξ.val ∂ν K)) K := by
    intro A B hA hAB hB hAK y hy hy0
    have hz : ∀ ξ : T, Specs.YeChenExp.CChainDef.chainPoissonKernel 0 ξ.val = 1 := chainPoissonKernel_zero
    have hd₀ := (hvK A B hA hAB hB hAK 0
      (hU.2.1 B ⟨hA.trans hAB.le, hB⟩).1.2.2.2).2 y hy hy0.symm
    have hcz : Specs.YeChenExp.CChainDef.chainChart U K 0 = 0 := chainChart_zero U K
    rw [hcz, show (∫ ξ : T, Specs.YeChenExp.CChainDef.chainPoissonKernel 0 ξ.val *
        Specs.YeChenExp.CChainDef.chainPoissonKernel (Specs.YeChenExp.CChainDef.chainChart U K y) ξ.val ∂ν K) =
        ∫ ξ : T, chainPoissonKernel (chainChart U K y) ξ.val ∂ν K by simp only [hz, one_mul]] at hd₀
    exact hd₀
  let l := 𝓝[>] (0 : ℝ)
  let μ := fun h => chainTruncationStepMeasure U K h
  let P := fun h => probabilityOrDirac (μ h)
  let : IsMarkovKernel ν := hν.1
  let Q₀ : ProbabilityMeasure T := ⟨ν K, inferInstance⟩
  let Q := Q₀.map ((↑) : T → ℂ)
  have hTm : MeasurableEmbedding ((↑) : T → ℂ) :=
    MeasurableEmbedding.subtype_coe isClosed_sphere.measurableSet
  have hmass : ∀ᶠ h in l, (P h : Measure ℂ) = μ h := by
    filter_upwards [eventually_step_size hK.2] with h hh
    have := chainTruncationStepMeasure_probability hΩ hU hKc hh.1 hh.2
    exact probabilityOrDirac_eq (μ h)
  have hweak : Tendsto P l (𝓝 Q) := by
    apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
    intro f
    have h := chainTruncationStepMeasure_tendsto hΩ hU hν K hK hv0 f
    have he : (∫ w, f w ∂(Q : Measure ℂ)) = ∫ ξ : T, f ξ.val ∂ν K := hTm.integral_map f
    rw [he]
    apply h.congr'
    filter_upwards [hmass] with h hh
    change (∫ z, f z ∂μ h) = ∫ z, f z ∂(P h : Measure ℂ)
    rw [hh]
  let f := chainFractionalGreenLoss U r K
  let A := chainDirectionalLoss U r K
  let g₀ := fun z : ℂ => if h : z ∈ T then A ⟨z,h⟩ else f z
  let g := fun z : ℂ => if z ∈ ClosedUnitDisk then g₀ z else 1
  have hbA := (chainDirectionalLoss_lowerSemicontinuous hΩ hU r hr K hKc).1
  have hls := (chainDirectionalLoss_lowerSemicontinuous hΩ hU r hr K hKc).2
  have hbf := (chainFractionalGreenLoss_continuous hΩ hU r hr K hKc).2.1
  have hdisj {z : ℂ} (hz : z ∈ unitDisk) : z ∉ T := by
    intro ht
    exact (not_lt_of_ge (mem_sphere.mp ht).ge) (mem_ball.mp hz)
  have hbg₀ (z : ℂ) (hz : z ∈ ClosedUnitDisk) : g₀ z ∈ Icc (0 : ℝ) 1 := by
    by_cases ht : z ∈ T
    · change (if h : z ∈ T then A ⟨z,h⟩ else f z) ∈ Icc 0 1
      rw [dite_eq_left ht]
      exact hbA ⟨z, ht⟩
    · have hzu : z ∈ unitDisk :=
        mem_ball.mpr (lt_of_le_of_ne (mem_closedBall.mp hz) (fun he => ht (mem_sphere.mpr he)))
      change (if h : z ∈ T then A ⟨z,h⟩ else f z) ∈ Icc 0 1
      rw [dite_eq_right ht]
      exact hbf hzu
  have hbg (z : ℂ) : g z ∈ Icc (0 : ℝ) 1 := by
    change (if z ∈ ClosedUnitDisk then g₀ z else 1) ∈ Icc 0 1
    split
    · exact hbg₀ z ‹_›
    · exact ⟨zero_le_one, le_rfl⟩
  have hg : LowerSemicontinuous g :=
    closedSet_lsc_extend isClosed_closedBall hls fun z hz => (hbg₀ z hz).2
  have hAeq (ξ : T) : g ξ.val = A ξ := by
    change (if ξ.val ∈ ClosedUnitDisk then (if h : ξ.val ∈ T then A ⟨ξ.val,h⟩ else f ξ.val)
      else 1) = _
    rw [ite_eq_left (sphere_subset_closedBall ξ.2), dite_eq_left ξ.2]
  have hgeq (z : ℂ) (hz : z ∈ unitDisk) : g z = f z := by
    change (if z ∈ ClosedUnitDisk then (if h : z ∈ T then A ⟨z,h⟩ else f z) else 1) = _
    rw [ite_eq_left (ball_subset_closedBall hz), dite_eq_right (hdisj hz)]
  have hInt (σ : Measure ℂ) [IsFiniteMeasure σ] : Integrable g σ :=
    (integrable_const (1 : ℝ)).mono' hg.measurable.aestronglyMeasurable
      (Eventually.of_forall fun z => by rw [Real.norm_eq_abs, abs_of_nonneg (hbg z).1]; exact (hbg z).2)
  have hfatou := lintegral_lsc_le_liminf hweak hg fun z => (hbg z).1
  have hQ : (∫ z, g z ∂(Q : Measure ℂ)) = ∫ ξ : T, A ξ ∂ν K := by
    change (∫ z, g z ∂(ν K).map Subtype.val) = _
    rw [hTm.integral_map]
    simp only [hAeq]
  let q := fun h : ℝ => (L K - L (K+h))/h
  let B := fun h : ℝ => (q h + h)/(1+h)
  have hqt : Tendsto q l (𝓝 (-deriv L K)) := by
    convert hd.hasDerivAt.tendsto_slope_zero_right.neg using 1
    ext h
    simp only [q, smul_eq_mul, div_eq_inv_mul]
    ring
  have hht : Tendsto (fun h : ℝ => h) l (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hBt : Tendsto B l (𝓝 (-deriv L K)) := by
    have h := (hqt.add hht).div (tendsto_const_nhds.add hht) (by norm_num : (1 : ℝ) + 0 ≠ 0)
    change Tendsto B l (𝓝 ((-deriv L K + 0)/(1+0))) at h
    simpa only [add_zero, div_one] using h
  have hqn : 0 ≤ -deriv L K := ge_of_tendsto hqt <| by
    filter_upwards [eventually_step_size hK.2] with h hh
    exact div_nonneg (chainTruncationLoss_step hΩ hU hr hKc hh.1 hh.2).1 hh.1.le
  have hstep : ∀ᶠ h in l, (∫ z, g z ∂(P h : Measure ℂ)) ≤ B h := by
    filter_upwards [hmass, eventually_step_size hK.2] with h hm hh
    have hIntEq : (∫ z, g z ∂(P h : Measure ℂ)) = ∫ z, f z ∂μ h := by
      rw [hm]
      apply integral_congr_ae
      exact (chainStepMeasure_carried hΩ hU hKc hh.1 hh.2).mono fun z hz => hgeq z hz.1
    rw [hIntEq]
    apply (le_div_iff₀ (by linarith [hh.1] : 0 < 1+h)).mpr
    have hs := chainTruncationLoss_differenceQuotient hΩ hU hr hKc hh.1 hh.2
    change (1 + h) * (∫ z, f z ∂μ h) - h ≤ q h at hs
    linarith
  have hli : ∀ σ : Measure ℂ, ∀ [IsFiniteMeasure σ],
      (∫⁻ z, ENNReal.ofReal (g z) ∂σ) = ENNReal.ofReal (∫ z, g z ∂σ) :=
    fun σ _ => (ofReal_integral_eq_lintegral_ofReal (hInt σ)
      (Eventually.of_forall fun z => (hbg z).1)).symm
  simp_rw [hli] at hfatou
  rw [hQ] at hfatou
  have hlim := (ENNReal.continuous_ofReal.tendsto _).comp hBt
  have hl := hfatou.trans ((liminf_le_liminf (hstep.mono fun h hh => ENNReal.ofReal_le_ofReal hh)).trans
    hlim.liminf_eq.le)
  have ha0 : 0 ≤ ∫ ξ : T, A ξ ∂ν K := integral_nonneg fun ξ => (hbA ξ).1
  have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top hl
  rw [ENNReal.toReal_ofReal ha0, ENNReal.toReal_ofReal hqn] at hh
  exact hh

/-- The total loss and the mass above the one-half threshold are controlled by the initial loss. -/
theorem chainDirectionalLoss_driving_bounds : chainDirectionalLoss_driving_bounds_type := by
  intro n Ω U ν hΩ hU hν r hr
  exact chainDirectionalLoss_integrate hΩ hU hν.1 hr
    ((chainDirectionalLoss_deriv_bound hΩ hU hν r hr).mono fun _ h => h.2)

end YeChenExp
