import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CTruncBorel
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CTruncDef
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CChainLipschitz
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Green
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic

noncomputable section

open Set Filter Metric D12Complex MeasureTheory
open scoped ENNReal Topology

namespace YeChenExp

open Specs.YeChenExp.CTruncBorel

local notation "S" => Specs.YeChenExp.CTruncDef.chainFractionalGreenLoss
local notation "A" => Specs.YeChenExp.CTruncDef.chainDirectionalLoss
local notation "G" => Specs.YeChenExp.Green.planeGreen
open private chain_pair chain_riemann disk_zero disk_open chain_inverse_zero
  from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CChainLipschitz
open private ball_simplyConnected ball_proper planeGreen_at_pole from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Green

private theorem chainComponent_eq {V : Set ℂ} (hV : IsChainDomain V) :
    connectedComponentIn V 0 = V :=
  hV.2.1.isPathConnected.isConnected.isPreconnected.connectedComponentIn hV.2.2.2

private theorem truncatedComponent_subset (U : ℝ → Set ℂ) (r K : ℝ) :
    chainTruncatedComponent U r K ⊆ U K :=
  connectedComponentIn_subset _ _ |>.trans inter_subset_left

private theorem truncatedComponent_domain {U : ℝ → Set ℂ} {r K : ℝ} (hr : 0 < r)
    (hK : IsChainDomain (U K)) : IsChainDomain (chainTruncatedComponent U r K) := by
  let B := ball (0 : ℂ) (r / 2)
  have hr' : 0 < r / 2 := by positivity
  have h0 : (0 : ℂ) ∈ U K ∩ B := ⟨hK.2.2.2, mem_ball_self hr'⟩
  have hconnected (V : Set ℂ) (hv : IsOpen V) (hs : IsSimplyConnected V) :
      IsConnected (sphereFinite '' V)ᶜ :=
    (simplyConnected_iff_sphericalComplement_connected V
      ⟨hs.nonempty, hv, hs.isPathConnected.isConnected.isPreconnected⟩).mp hs
  -- Both spherical complements contain infinity, so their union is connected.
  let E := (sphereFinite '' (U K ∩ B))ᶜ
  have hinfty (V : Set ℂ) : sphereInfty ∈ (sphereFinite '' V)ᶜ :=
    fun ⟨z, _, hz⟩ => OnePoint.coe_ne_infty z hz
  have hInjective : Function.Injective sphereFinite := OnePoint.isOpenEmbedding_coe.injective
  have hE : IsConnected E := by
    dsimp only [E]
    rw [image_inter hInjective, compl_inter]
    exact (hconnected (U K) hK.1 hK.2.1).union
      ⟨sphereInfty, hinfty _, hinfty _⟩ (hconnected B isOpen_ball (ball_simplyConnected _ hr'))
  have hEc : IsCompact E :=
    ((OnePoint.isOpenEmbedding_coe (X := ℂ)).isOpenMap _ (hK.1.inter isOpen_ball)).isClosed_compl.isCompact
  have heq : sphereFinite ⁻¹' Eᶜ = U K ∩ B := by
    dsimp only [E]
    rw [compl_compl, preimage_image_eq _ hInjective]
  obtain ⟨hd, hs⟩ := spherical_continuum_planeComponent E hEc hE (hinfty _) 0
    (heq ▸ h0)
  rw [heq] at hd hs
  refine ⟨hd.2.1, hs, ?_, mem_connectedComponentIn h0⟩
  intro he
  exact hK.2.2.1 (eq_univ_of_univ_subset (he ▸ truncatedComponent_subset U r K))

private theorem truncatedDisk_mem {U : ℝ → Set ℂ} {r K : ℝ} {z : ℂ}
    (hK : IsChainDomain (U K)) (hz : z ∈ unitDisk) :
    z ∈ chainTruncatedDisk U r K ↔ chainInverseChart U K z ∈ chainTruncatedComponent U r K := by
  obtain ⟨_, _, _, _, hl, hr⟩ := chain_pair hK
  constructor
  · rintro ⟨x, hx, rfl⟩
    rwa [hr (truncatedComponent_subset U r K hx)]
  · intro h
    exact ⟨_, h, hl hz⟩

private theorem truncatedDisk_subset {U : ℝ → Set ℂ} {r K : ℝ}
    (hK : IsChainDomain (U K)) : chainTruncatedDisk U r K ⊆ unitDisk := by
  rintro _ ⟨x, hx, rfl⟩
  exact (chain_pair hK).2.2.2.1 (truncatedComponent_subset U r K hx)

private theorem truncated_pair {U : ℝ → Set ℂ} {r K : ℝ} (hr : 0 < r)
    (hK : IsChainDomain (U K)) :
    BiholomorphicPair (chainTruncatedComponent U r K) (chainTruncatedDisk U r K)
      (chainChart U K) (chainInverseChart U K) := by
  have hC := truncatedComponent_domain hr hK
  have hsub := truncatedDisk_subset (r := r) hK
  obtain ⟨hψ, hφ, _, _, hl, hright⟩ := chain_pair hK
  have hinv : ContinuousOn (chainInverseChart U K) unitDisk :=
    fun z hz => (hψ.2 z hz).continuousAt.continuousWithinAt
  have hD : IsOpen (chainTruncatedDisk U r K) := by
    have heq : chainTruncatedDisk U r K =
        unitDisk ∩ chainInverseChart U K ⁻¹' chainTruncatedComponent U r K := by
      ext z
      exact ⟨fun h => ⟨hsub h, (truncatedDisk_mem hK (hsub h)).mp h⟩,
        fun h => (truncatedDisk_mem hK h.1).mpr h.2⟩
    rw [heq]
    exact hinv.isOpen_inter_preimage disk_open hC.1
  exact ⟨⟨hC.1, fun z hz => hφ.2 z (truncatedComponent_subset U r K hz)⟩,
    ⟨hD, fun z hz => hψ.2 z (hsub hz)⟩, fun _ hz => mem_image_of_mem _ hz,
    fun _ hz => (truncatedDisk_mem hK (hsub hz)).mp hz,
    fun _ hz => hright (truncatedComponent_subset U r K hz), fun _ hz => hl (hsub hz)⟩

private theorem truncatedDisk_domain {U : ℝ → Set ℂ} {r K : ℝ} (hr : 0 < r)
    (hK : IsChainDomain (U K)) : IsChainDomain (chainTruncatedDisk U r K) := by
  have hC := truncatedComponent_domain hr hK
  have hp := truncated_pair hr hK
  let e := PlanarEquivalences.biholomorphicPairHomeomorph hp
  refine ⟨hp.2.1.1, e.toHomotopyEquiv.simplyConnectedSpace_iff.mp hC.2.1,
    ?_, ?_⟩
  · intro he
    exact ball_proper 0 1 (eq_univ_of_univ_subset (he ▸ truncatedDisk_subset hK))
  · simpa only [chainChart_zero] using hp.2.2.1 hC.2.2.2

theorem chainTruncation_domains : chainTruncation_domains_type := by
  intro n Ω U _ hU r hr K hK
  have h := (hU.2.1 K hK).1
  exact ⟨truncatedComponent_domain hr h, truncatedDisk_domain hr h, truncatedDisk_subset h⟩

private theorem unitDisk_domain : IsChainDomain unitDisk :=
  ⟨disk_open, ball_simplyConnected _ zero_lt_one, ball_proper _ _, disk_zero⟩

private theorem planeGreen_nonneg {V : Set ℂ} (hV : IsChainDomain V) (z : ℂ) :
    0 ≤ G V 0 z := by
  by_cases hz : z = 0
  · subst z
    rw [planeGreen_at_pole]
  by_cases h : z ∈ connectedComponentIn V 0
  · exact (planeGreen_pos (chain_riemann hV) h hz).le
  · rw [planeGreen_zero h]

private theorem planeGreen_continuousAt {V : Set ℂ} (hV : IsChainDomain V) {z : ℂ}
    (hz : z ≠ 0) : ContinuousAt (G V 0) z := by
  have h := chain_riemann hV
  by_cases hm : z ∈ connectedComponentIn V 0
  · have hh := planeGreen_harmonic h
    exact (hh.2.1.continuousOn z ⟨hm, hz⟩).continuousAt (hh.1.mem_nhds ⟨hm, hz⟩)
  · rw [ContinuousAt, planeGreen_zero hm]
    exact planeGreen_boundary h hm

private theorem diskGreen_formula {z : ℂ} (hz : z ∈ unitDisk) :
    G unitDisk 0 z = -Real.log ‖z‖ := by
  simpa using planeGreen_unitDisk disk_zero hz

private theorem diskGreen_pos {z : ℂ} (hz : z ∈ unitDisk) (hn : z ≠ 0) :
    0 < G unitDisk 0 z :=
  planeGreen_pos (chain_riemann unitDisk_domain) ((chainComponent_eq unitDisk_domain).symm ▸ hz) hn

private theorem fractionalLoss_eq {U : ℝ → Set ℂ} {r K : ℝ}
    {z : ℂ} (hz : z ≠ 0) :
    S U r K z =
      1 - G (chainTruncatedDisk U r K) 0 z / G unitDisk 0 z := by
  simp only [Specs.YeChenExp.CTruncDef.chainFractionalGreenLoss, if_neg hz]
  rfl

private theorem fractionalLoss_zero (U : ℝ → Set ℂ) (r K : ℝ) :
    S U r K 0 = 0 := by
  simp [Specs.YeChenExp.CTruncDef.chainFractionalGreenLoss]

private theorem fractionalLoss_continuousAt_zero {U : ℝ → Set ℂ} {r K : ℝ}
    (hD : IsChainDomain (chainTruncatedDisk U r K)) :
    ContinuousAt (S U r K) 0 := by
  -- The two logarithmic singularities cancel in the numerator.
  have hregV := planeGreen_regular_limit (chain_riemann hD)
  have hregD := planeGreen_regular_limit (chain_riemann unitDisk_domain)
  have hdiff :
      Tendsto (fun z : ℂ => G unitDisk 0 z - G (chainTruncatedDisk U r K) 0 z)
        (𝓝[≠] 0) (𝓝 (Real.log (conformalRadius unitDisk 0) -
          Real.log (conformalRadius (chainTruncatedDisk U r K) 0))) := by
    convert hregD.sub hregV using 1
    ext z
    ring
  have hlog : Tendsto (fun z : ℂ => -Real.log ‖z‖) (𝓝[≠] 0) atTop :=
    tendsto_neg_atTop_iff.mpr (Real.tendsto_log_nhdsGT_zero.comp tendsto_norm_nhdsNE_zero)
  have hdisk : ∀ᶠ z in 𝓝[≠] (0 : ℂ), z ∈ unitDisk :=
    mem_nhdsWithin_of_mem_nhds (disk_open.mem_nhds disk_zero)
  have hInv : Tendsto (fun z : ℂ => (G unitDisk 0 z)⁻¹) (𝓝[≠] 0) (𝓝 0) :=
    (tendsto_inv_atTop_zero.comp hlog).congr'
      (hdisk.mono fun z hz => by simp only [Function.comp_apply, diskGreen_formula hz])
  have ht := hdiff.mul hInv
  rw [mul_zero] at ht
  have hs : Tendsto (S U r K) (𝓝[≠] 0) (𝓝 0) := by
    apply ht.congr'
    filter_upwards [hdisk, self_mem_nhdsWithin (s := ({0}ᶜ : Set ℂ))] with z hz hn
    rw [fractionalLoss_eq hn]
    field_simp [(diskGreen_pos hz hn).ne']
  rw [← fractionalLoss_zero U r K] at hs
  exact continuousAt_iff_punctured_nhds.mpr hs

theorem chainFractionalGreenLoss_continuous : chainFractionalGreenLoss_continuous_type := by
  intro n Ω U hΩ hU r hr K hK
  obtain ⟨_, hD, hsub⟩ := chainTruncation_domains hΩ hU r hr K hK
  have hmono z := planeGreen_mono (y := z) (chain_riemann hD) (chain_riemann unitDisk_domain) hsub
  refine ⟨?_, ?_, ?_⟩
  · intro z hz
    by_cases hn : z = 0
    · subst z
      exact (fractionalLoss_continuousAt_zero hD).continuousWithinAt
    · have hh := (continuousAt_const (y := (1 : ℝ))).sub ((planeGreen_continuousAt hD hn).div
          (planeGreen_continuousAt unitDisk_domain hn) (diskGreen_pos hz hn).ne')
      apply (hh.congr ?_).continuousWithinAt
      filter_upwards [isClosed_singleton.isOpen_compl.mem_nhds (show z ∉ ({0} : Set ℂ) from hn)]
        with w hw
      exact (fractionalLoss_eq hw).symm
  · intro z hz
    by_cases hn : z = 0
    · subst z
      rw [fractionalLoss_zero]
      exact ⟨le_rfl, zero_le_one⟩
    · rw [fractionalLoss_eq hn]
      have hp := diskGreen_pos hz hn
      exact ⟨sub_nonneg.mpr ((div_le_one hp).mpr (hmono z)),
        sub_le_self _ (div_nonneg (planeGreen_nonneg hD z) hp.le)⟩
  · rintro z ⟨_, hz⟩
    have hn : z ≠ 0 := fun he => hz (he ▸ hD.2.2.2)
    rw [fractionalLoss_eq hn, planeGreen_zero ((chainComponent_eq hD).symm ▸ hz), zero_div, sub_zero]

private theorem truncatedGreen_transport {U : ℝ → Set ℂ} {r K : ℝ} (hr : 0 < r)
    (hK : IsChainDomain (U K)) {z : ℂ} (hz : z ∈ unitDisk) :
    G (chainTruncatedDisk U r K) 0 z =
      G (chainTruncatedComponent U r K) 0 (chainInverseChart U K z) := by
  have hC := truncatedComponent_domain hr hK
  have hD := truncatedDisk_domain hr hK
  have heC := chainComponent_eq hC
  have heD := chainComponent_eq hD
  have hp := truncated_pair hr hK
  by_cases h : z ∈ chainTruncatedDisk U r K
  · have hf : IsBiholomorphism (connectedComponentIn (chainTruncatedDisk U r K) 0)
        (connectedComponentIn (chainTruncatedComponent U r K) (chainInverseChart U K 0))
        (chainInverseChart U K) := by
      rw [chain_inverse_zero hK, heC, heD]
      exact ⟨_, hp.2.1, hp.1, hp.2.2.2.1, hp.2.2.1, hp.2.2.2.2.2, hp.2.2.2.2.1⟩
    have hCr : IsRiemannComponent (chainTruncatedComponent U r K) (chainInverseChart U K 0) := by
      rw [chain_inverse_zero hK]
      exact chain_riemann hC
    have hinv := planeGreen_biholomorphic (chain_riemann hD) hCr hf (heD.symm ▸ h)
    rw [chain_inverse_zero hK] at hinv
    exact hinv.symm
  · rw [planeGreen_zero (heD.symm ▸ h), planeGreen_zero
      (heC.symm ▸ (not_congr (truncatedDisk_mem hK hz)).mp h)]

private theorem truncatedComponent_antitone {n : ℕ} {Ω : Fin (n + 1) → Set ℂ}
    {U : ℝ → Set ℂ} (hU : IsChainInterpolation Ω U) (r : ℝ) :
    AntitoneOn (chainTruncatedComponent U r) (Icc 0 (chainEndTime Ω)) :=
  fun _ hK _ hL hle => connectedComponentIn_mono _
    (inter_subset_inter_left _ (hU.1 hK hL hle))

private theorem truncatedGreen_measurable {n : ℕ} {Ω : Fin (n + 1) → Set ℂ}
    {U : ℝ → Set ℂ} (hU : IsChainInterpolation Ω U) {r : ℝ} (hr : 0 < r) :
    Measurable (fun p : Icc 0 (chainEndTime Ω) × ℂ => G (chainTruncatedComponent U r p.1) 0 p.2) := by
  classical
  let J := Icc 0 (chainEndTime Ω)
  let P := ({0}ᶜ : Set ℂ)
  let g (z : P) (K : J) := G (chainTruncatedComponent U r K) 0 z
  have hdomain (K : J) := truncatedComponent_domain hr (hU.2.1 K K.prop).1
  have hg : Measurable (Function.uncurry g) := by
    apply measurable_uncurry_of_continuous_of_measurable
    · intro K
      apply continuous_iff_continuousAt.mpr
      intro z
      exact (planeGreen_continuousAt (hdomain K) z.prop).comp continuous_subtype_val.continuousAt
    · intro z
      apply Antitone.measurable
      intro K L hKL
      exact planeGreen_mono (chain_riemann (hdomain L)) (chain_riemann (hdomain K))
        (truncatedComponent_antitone hU r K.prop L.prop hKL)
  -- This measurable map agrees with the inclusion into the punctured plane
  -- away from zero. The real Green representative is filled with zero there.
  let a (z : ℂ) : P :=
    ⟨if z = 0 then 1 else z, by
      change (if z = 0 then (1 : ℂ) else z) ≠ 0
      split <;> simp_all⟩
  have ha : Measurable a := by
    apply Measurable.subtype_mk
    exact Measurable.ite (measurableSet_singleton 0) measurable_const measurable_id
  have hcomp := hg.comp ((ha.comp (measurable_snd (α := J))).prodMk measurable_fst)
  have hmeas : Measurable (fun p : J × ℂ =>
      if p.2 = 0 then 0 else Function.uncurry g (a p.2, p.1)) :=
    Measurable.ite ((measurableSet_singleton 0).preimage measurable_snd) measurable_const hcomp
  convert hmeas using 1
  funext p
  by_cases h : p.2 = 0
  · simp [h, planeGreen_at_pole]
  · simp [h, a, g, Function.uncurry]

private theorem inverseChart_measurable {n : ℕ} {Ω : Fin (n + 1) → Set ℂ}
    {U : ℝ → Set ℂ} (hΩ : IsFiniteDomainChain Ω) (hU : IsChainInterpolation Ω U) :
    Measurable (fun p : Icc 0 (chainEndTime Ω) × unitDisk => chainInverseChart U p.1 p.2) := by
  apply measurable_uncurry_of_continuous_of_measurable (u := fun (K : Icc 0 (chainEndTime Ω)) (z : unitDisk) => chainInverseChart U K z)
  · intro z
    obtain ⟨C, hC⟩ := chainInverseChart_lipschitz hΩ hU {z.val} isCompact_singleton
      (singleton_subset_iff.mpr z.prop)
    exact (hC z (mem_singleton _)).continuousOn.domRestrict
  · intro K
    have hc : ContinuousOn (chainInverseChart U K) unitDisk := fun z hz =>
      ((chain_pair (hU.2.1 K K.prop).1).1.2 z hz).continuousAt.continuousWithinAt
    exact hc.domRestrict.measurable

theorem chainFractionalGreenLoss_measurable : chainFractionalGreenLoss_measurable_type := by
  classical
  intro n Ω U hΩ hU r hr
  let J := Icc 0 (chainEndTime Ω)
  have hz : Measurable (fun p : J × unitDisk => (p.2 : ℂ)) :=
    measurable_subtype_coe.comp measurable_snd
  have hnum := (truncatedGreen_measurable hU hr).comp
    (measurable_fst.prodMk (inverseChart_measurable hΩ hU))
  have hden : Measurable (fun p : J × unitDisk => -Real.log ‖(p.2 : ℂ)‖) :=
    (Real.measurable_log.comp hz.norm).neg
  have hm : Measurable (fun p : J × unitDisk =>
      if (p.2 : ℂ) = 0 then 0 else 1 -
        G (chainTruncatedComponent U r p.1) 0 (chainInverseChart U p.1 p.2) /
          (-Real.log ‖(p.2 : ℂ)‖)) :=
    Measurable.ite ((measurableSet_singleton 0).preimage hz) measurable_const
      (measurable_const.sub (hnum.div hden))
  convert hm using 1
  funext p
  by_cases h : (p.2 : ℂ) = 0
  · simp [h, fractionalLoss_zero]
  · have hK := (hU.2.1 _ p.1.prop).1
    rw [ite_eq_right h, fractionalLoss_eq h,
      truncatedGreen_transport hr hK p.2.prop, diskGreen_formula p.2.prop]

private theorem disk_nhds_neBot {z : ℂ} (hz : z ∈ closedBall 0 1) :
    NeBot (𝓝[unitDisk] z) :=
  mem_closure_iff_nhdsWithin_neBot.mp (by
    change z ∈ closure (ball 0 1)
    rwa [closure_ball 0 one_ne_zero])

private theorem disk_eventual_bounds {f : ℂ → ℝ} (hf : MapsTo f unitDisk (Icc 0 1)) (z : ℂ) :
    (∀ᶠ w in 𝓝[unitDisk] z, 0 ≤ f w) ∧ (∀ᶠ w in 𝓝[unitDisk] z, f w ≤ 1) :=
  have h : ∀ᶠ w in 𝓝[unitDisk] z, w ∈ unitDisk := self_mem_nhdsWithin
  ⟨h.mono fun _ hw => (hf hw).1, h.mono fun _ hw => (hf hw).2⟩

private theorem disk_liminf_ge_of_ball {f : ℂ → ℝ} (hf : MapsTo f unitDisk (Icc 0 1))
    {z w : ℂ} (hw : w ∈ closedBall 0 1) {δ q : ℝ} (hball : w ∈ ball z δ)
    (h : ∀ y ∈ ball z δ ∩ unitDisk, q ≤ f y) :
    q ≤ liminf f (𝓝[unitDisk] w) := by
  have := disk_nhds_neBot hw
  have hb := disk_eventual_bounds hf w
  have he : ∀ᶠ y in 𝓝[unitDisk] w, y ∈ ball z δ :=
    mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds hball)
  exact le_liminf_of_le (isCoboundedUnder_ge_of_eventually_le _ hb.2)
    ((he.and self_mem_nhdsWithin).mono fun y hy => h y hy)

theorem chainDirectionalLoss_lowerSemicontinuous :
    chainDirectionalLoss_lowerSemicontinuous_type := by
  classical
  intro n Ω U hΩ hU r hr K hK
  obtain ⟨hc, hb, _⟩ := chainFractionalGreenLoss_continuous hΩ hU r hr K hK
  let f := S U r K
  refine ⟨?_, ?_⟩
  · intro ξ
    have := disk_nhds_neBot (sphere_subset_closedBall ξ.prop)
    have h := disk_eventual_bounds hb ξ.val
    exact ⟨le_liminf_of_le (isCoboundedUnder_ge_of_eventually_le _ h.2) h.1,
      liminf_le_of_frequently_le h.2.frequently ⟨0, h.1⟩⟩
  · intro z hz a ha
    by_cases ht : z ∈ T
    · have hz' : a < liminf f (𝓝[unitDisk] z) := by
        simpa only [dite_eq_left ht, Specs.YeChenExp.CTruncDef.chainDirectionalLoss, f] using ha
      obtain ⟨q, haq, hq⟩ := exists_between hz'
      obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.mp
        (eventually_lt_of_lt_liminf hq ⟨0, (disk_eventual_bounds hb z).1⟩)
      filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds (mem_ball_self hδ)),
        self_mem_nhdsWithin] with w hw hwc
      by_cases hwt : w ∈ T
      · rw [dite_eq_left hwt]
        exact haq.trans_le (disk_liminf_ge_of_ball hb hwc hw (fun y hy => (hball hy).le))
      · rw [dite_eq_right hwt]
        have hwi : w ∈ unitDisk :=
          lt_of_le_of_ne (mem_closedBall.mp hwc) (fun he => hwt (mem_sphere.mpr he))
        exact haq.trans (hball ⟨hw, hwi⟩)
    · have hzi : z ∈ unitDisk :=
        lt_of_le_of_ne (mem_closedBall.mp hz) (fun he => ht (mem_sphere.mpr he))
      have ha' : a < f z := by simpa only [dite_eq_right ht] using ha
      have hnear : ∀ᶠ w in 𝓝 z, w ∈ unitDisk := disk_open.mem_nhds hzi
      have hfa : ∀ᶠ w in 𝓝 z, a < f w :=
        (hc z hzi).continuousAt (disk_open.mem_nhds hzi) (Ioi_mem_nhds ha')
      filter_upwards [hnear.filter_mono nhdsWithin_le_nhds, hfa.filter_mono nhdsWithin_le_nhds]
        with w hwi hwf
      have hnot : w ∉ T := fun ht' => (not_lt_of_ge (mem_sphere.mp ht').ge) (mem_ball.mp hwi)
      simpa only [dite_eq_right hnot] using hwf

/-- A strict superlevel of the lower limit can be tested on a countable dense disk set. -/
private theorem lt_disk_liminf_iff {f : ℂ → ℝ} (hc : ContinuousOn f unitDisk)
    (hb : MapsTo f unitDisk (Icc 0 1)) {s : Set unitDisk} (hs : Dense s)
    {z : ℂ} (hz : z ∈ closedBall 0 1) (a : ℝ) :
    a < liminf f (𝓝[unitDisk] z) ↔
      ∃ q : ℚ, a < (q : ℝ) ∧ ∃ δ : ℚ, 0 < (δ : ℝ) ∧
        ∀ w : s, dist (w.val : ℂ) z < (δ : ℝ) → (q : ℝ) ≤ f w.val := by
  constructor
  · intro h
    obtain ⟨q, haq, hq⟩ := exists_rat_btwn h
    obtain ⟨ε, he, hb'⟩ := Metric.mem_nhdsWithin_iff.mp
      (eventually_lt_of_lt_liminf hq ⟨0, (disk_eventual_bounds hb z).1⟩)
    obtain ⟨δ, hδ, hδε⟩ := exists_rat_btwn he
    exact ⟨q, haq, δ, hδ, fun w hw => (hb' ⟨hw.trans hδε, w.val.prop⟩).le⟩
  · rintro ⟨q, haq, δ, hδ, htest⟩
    apply haq.trans_le (disk_liminf_ge_of_ball hb hz (mem_ball_self hδ) ?_)
    intro w hw
    by_contra! hn
    let V : Set unitDisk := {x | dist (x : ℂ) z < (δ : ℝ) ∧ f x < (q : ℝ)}
    have ho : IsOpen V :=
      (isOpen_lt (continuous_subtype_val.dist continuous_const) continuous_const).inter
        (isOpen_lt hc.domRestrict continuous_const)
    obtain ⟨v, hvs, hv⟩ := hs.exists_mem_open ho ⟨⟨w, hw.2⟩, hw.1, hn⟩
    exact (not_lt_of_ge (htest ⟨v, hvs⟩ hv.1)) hv.2

theorem chainDirectionalLoss_measurable : chainDirectionalLoss_measurable_type := by
  classical
  intro n Ω U hΩ hU r hr
  let J := Icc 0 (chainEndTime Ω)
  obtain ⟨s, hcount, hdense⟩ := TopologicalSpace.exists_countable_dense unitDisk
  have := hcount.toEncodable
  have hm := chainFractionalGreenLoss_measurable hΩ hU r hr
  apply measurable_of_Ioi
  intro a
  have heq : (fun p : J × T => A U r p.1 p.2) ⁻¹' Ioi a =
      ⋃ q : {q : ℚ // a < (q : ℝ)}, ⋃ δ : {δ : ℚ // 0 < (δ : ℝ)}, ⋂ w : s,
        {p : J × T | dist (w.val : ℂ) (p.2 : ℂ) < (δ.val : ℝ) →
          (q.val : ℝ) ≤ S U r p.1 w.val} := by
    ext p
    have h := chainFractionalGreenLoss_continuous hΩ hU r hr p.1 p.1.prop
    simpa only [mem_preimage, mem_Ioi, mem_iUnion, mem_iInter, mem_ofPred_eq,
      Subtype.exists, exists_prop, Specs.YeChenExp.CTruncDef.chainDirectionalLoss] using
      lt_disk_liminf_iff h.1 h.2.1 hdense (sphere_subset_closedBall p.2.prop) a
  rw [heq]
  apply MeasurableSet.iUnion
  intro q
  apply MeasurableSet.iUnion
  intro δ
  apply MeasurableSet.iInter
  intro w
  have hdist : Measurable (fun p : J × T => dist (w.val : ℂ) (p.2 : ℂ)) :=
    measurable_const.dist (measurable_subtype_coe.comp measurable_snd)
  have hS : Measurable (fun p : J × T => S U r p.1 w.val) :=
    hm.comp (measurable_fst.prodMk measurable_const)
  exact (measurableSet_lt hdist measurable_const).compl.union
    (measurableSet_le measurable_const hS) |>.congr (by
      ext p
      simp only [mem_union, mem_compl_iff, mem_ofPred_eq]
      tauto)

end YeChenExp
