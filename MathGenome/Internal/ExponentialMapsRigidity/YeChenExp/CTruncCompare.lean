import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CTruncCompare
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CTruncBorel
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CHarmonicBoundary
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Poisson
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch10.ClassicalDomains

noncomputable section

open Set Filter Metric D12Complex MeasureTheory InnerProductSpace
open scoped ENNReal Topology

namespace YeChenExp

open Specs.YeChenExp.CTruncCompare
open D12Complex.HarmonicFoundation (harmonicOn_iff_harmonicOnNhd)
open private chain_pair chain_riemann disk_zero disk_open chain_inverse_zero
  chain_transition_data chain_transition_deriv from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CChainLipschitz
open private chainComponent_eq unitDisk_domain diskGreen_formula diskGreen_pos
  planeGreen_nonneg planeGreen_continuousAt truncatedComponent_domain
  truncatedComponent_antitone truncatedComponent_subset truncatedDisk_subset
  truncatedDisk_domain truncatedDisk_mem truncatedGreen_transport fractionalLoss_eq from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CTruncBorel
open private ball_simplyConnected from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Green
open private angular_integral circle_map_continuousOn from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CHarmonicBoundary

local notation "G" => Specs.YeChenExp.Green.planeGreen

abbrev chainInnerTransitionDomain : chainInnerTransitionDomain_type :=
  Specs.YeChenExp.CTruncCompare.chainInnerTransitionDomain
abbrev chainInnerTransitionMeasure : chainInnerTransitionMeasure_type :=
  Specs.YeChenExp.CTruncCompare.chainInnerTransitionMeasure
abbrev chainTruncationStepMeasure : chainTruncationStepMeasure_type :=
  Specs.YeChenExp.CTruncCompare.chainTruncationStepMeasure

private theorem step_time {J K h : ℝ} (hK : K ∈ Icc 0 J) (hh : 0 < h)
    (hJ : h ≤ J - K) : K + h ∈ Icc 0 J :=
  ⟨by linarith [hK.1], by linarith⟩

private theorem closedBall_subset_unit {t : ℝ} (ht : t < 1) :
    closedBall (0 : ℂ) t ⊆ unitDisk :=
  fun _ hz => mem_ball.mpr ((mem_closedBall.mp hz).trans_lt ht)

private theorem mem_sphere_ne_zero {t : ℝ} (ht : 0 < t) {z : ℂ} (hz : z ∈ sphere 0 t) :
    z ≠ 0 := by
  intro he
  subst z
  exact ht.ne' ((show (0 : ℝ) = t by simpa [mem_sphere] using hz).symm)

private theorem circleIntegral_eq {I : ℂ → ℂ} (hI : HolomorphicOn unitDisk I)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) {u : ℂ → ℝ}
    (hu : StronglyMeasurable u) :
    (∫ z, u z ∂(riemannCircleMeasure I t : Measure ℂ)) =
      Real.circleAverage (u ∘ I) 0 t := by
  rw [riemannCircleMeasure, Specs.YeChenExp.CHarmonicBoundary.riemannCircleMeasure,
    ProbabilityMeasure.toMeasure_map,
    integral_map_of_stronglyMeasurable
      ((continuousOn_univ.mp (circle_map_continuousOn hI ht)).measurable)
      hu, angular_integral, Real.circleAverage_def]
  rfl

private theorem green_measurable_of_domain {V : Set ℂ} (hV : IsChainDomain V) :
    Measurable (G V 0) :=
  (show ContinuousOn (G V 0) ({0}ᶜ : Set ℂ) from fun _ hz =>
    (planeGreen_continuousAt hV hz).continuousWithinAt).measurable_of_countable_compl
      (by simp)

theorem chainInnerTransitionGreenMean : chainInnerTransitionGreenMean_type := by
  intro n Ω U hΩ hU K h t hK hh hJ ht
  have hL := step_time hK hh hJ
  have hle : K ≤ K + h := by linarith
  obtain ⟨hI, hm, hi, h0⟩ := chain_transition_data (hU.2.1 K hK).1
    (hU.2.1 (K+h) hL).1 (hU.1 hK hL hle)
  obtain ⟨Q, hQ, hQ0, hQexp⟩ := chainTransition_log hΩ hU K hK (K+h) hL hle
  let q : ℂ → ℝ := fun z => (Q z).re
  have hq : HarmonicOn unitDisk q := (harmonicOn_iff_harmonicOnNhd _ _ disk_open).mpr
    (fun z hz => ((show DifferentiableOn ℂ Q unitDisk from fun w hw =>
      (hQ.2 w hw).differentiableWithinAt).analyticOnNhd disk_open z hz).harmonicAt_re)
  change (∫ z, G unitDisk 0 z ∂(riemannCircleMeasure (chainTransition U K (K + h)) t :
    Measure ℂ)) = _
  rw [circleIntegral_eq hI ht (green_measurable_of_domain unitDisk_domain).stronglyMeasurable]
  have he : EqOn (G unitDisk 0 ∘ chainTransition U K (K+h))
      (fun z => q z - Real.log t) (sphere 0 t) := by
    intro z hz
    have hzD := closedBall_subset_unit ht.2 (sphere_subset_closedBall hz)
    have hn := mem_sphere_ne_zero ht.1 hz
    have hnorm : ‖z‖ = t := by simpa [mem_sphere, dist_zero_right] using hz
    have hd := congrArg norm (hQexp z hzD).1
    change ‖Complex.exp (-Q z)‖ = ‖dslope (chainTransition U K (K+h)) 0 z‖ at hd
    rw [Complex.norm_exp, Complex.neg_re, dslope_of_ne _ hn, slope_def_field, h0, sub_zero, sub_zero,
      norm_div, hnorm] at hd
    have hlog : Real.log ‖chainTransition U K (K+h) z‖ = -(Q z).re + Real.log t := by
      rw [(div_eq_iff ht.1.ne').mp hd.symm, Real.log_mul (Real.exp_ne_zero _) ht.1.ne', Real.log_exp]
    rw [Function.comp_apply, diskGreen_formula (hm hzD), hlog]
    dsimp [q]
    ring
  rw [Real.circleAverage_congr_sphere (by simpa only [abs_of_pos ht.1] using he)]
  have hqs : HarmonicOn unitDisk (fun z => q z - Real.log t) :=
    (harmonicOn_iff_harmonicOnNhd _ _ disk_open).mpr
      (((harmonicOn_iff_harmonicOnNhd _ _ disk_open).mp hq).sub
        (harmonicOnNhd_const _))
  rw [harmonic_mean_value _ _ hqs 0 t ht.1 (closedBall_subset_unit ht.2)]
  simp [q, hQ0]

private theorem continuousOn_holomorphic {V : Set ℂ} {f : ℂ → ℂ}
    (hf : HolomorphicOn V f) : ContinuousOn f V :=
  fun z hz => (hf.2 z hz).continuousAt.continuousWithinAt

private theorem closed_disk_mean {u : ℂ → ℝ} {t : ℝ} (ht : 0 < t)
    (hc : ContinuousOn u (closedBall 0 t)) (hu : HarmonicOn (ball 0 t) u) :
    Real.circleAverage u 0 t = u 0 := by
  apply InnerProductSpace.HarmonicContOnCl.circleAverage_eq
  rw [abs_of_pos ht]
  exact ⟨(harmonicOn_iff_harmonicOnNhd _ _ isOpen_ball).mp hu,
    by simpa only [closure_ball _ ht.ne'] using hc⟩

private theorem harmonic_sub_on {V : Set ℂ} {u v : ℂ → ℝ}
    (hu : HarmonicOn V u) (hv : HarmonicOn V v) : HarmonicOn V (fun z => u z - v z) := by
  let eq := harmonicOn_iff_harmonicOnNhd V
  exact (eq _ hu.1).mpr (((eq _ hu.1).mp hu).sub ((eq _ hu.1).mp hv))

private theorem restrict_harmonic {V B : Set ℂ} {u : ℂ → ℝ}
    (hu : HarmonicOn V u) (hB : IsOpen B) (hBV : B ⊆ V) : HarmonicOn B u :=
  ⟨hB, hu.2.1.mono hBV, fun z hz => hu.2.2 z (hBV hz)⟩

private theorem bounded_harmonic_le_boundary {V C : Set ℂ} {u : ℂ → ℝ}
    (hC : IsClosed C) (hVC : V ⊆ C) (hb : Bornology.IsBounded V)
    (hu : HarmonicOn V u) (hc : ContinuousOn u C)
    (hu0 : ∀ z ∈ frontier V, u z ≤ 0) : ∀ z ∈ V, u z ≤ 0 := by
  apply harmonic_boundary_maximum V u 0 hb hu
  intro z hz ε hε
  have hzC : z ∈ C := closure_minimal hVC hC (frontier_subset_closure hz)
  obtain ⟨δ, hδ, hd⟩ := Metric.continuousWithinAt_iff.mp (hc z hzC) ε hε
  refine ⟨δ, hδ, fun y hy hyδ => ?_⟩
  have hd' := hd (hVC hy) hyδ
  rw [Real.dist_eq, abs_lt] at hd'
  linarith [hd'.2, hu0 z hz]

private def greenRegular (V : Set ℂ) (z : ℂ) : ℝ :=
  if z = 0 then Real.log (conformalRadius V 0) else G V 0 z + Real.log ‖z‖

private theorem harmonic_greenRegular {V : Set ℂ} (hV : IsChainDomain V) :
    HarmonicOn V (greenRegular V) := by
  have h := planeGreen_regular_part (chain_riemann hV)
  rw [chainComponent_eq hV] at h
  unfold greenRegular
  simpa only [sub_zero] using h

private theorem continuous_greenRegular {V : Set ℂ} (hV : IsChainDomain V) :
    Continuous (greenRegular V) := by
  rw [continuous_iff_continuousAt]
  intro z
  by_cases hz : z = 0
  · subst z
    exact ((harmonic_greenRegular hV).2.1.continuousOn 0 hV.2.2.2).continuousAt (hV.1.mem_nhds hV.2.2.2)
  · apply ((planeGreen_continuousAt hV hz).add
        ((Real.continuousAt_log (norm_ne_zero_iff.mpr hz)).comp continuous_norm.continuousAt)).congr
    filter_upwards [isOpen_compl_singleton.mem_nhds hz] with y hy
    simp [greenRegular, show y ≠ 0 from hy]

private theorem component_of_mem_closure {V : Set ℂ} {x y : ℂ} (hx : x ∈ V)
    (hy : y ∈ V) (h : y ∈ closure (connectedComponentIn V x)) :
    y ∈ connectedComponentIn V x := by
  rw [connectedComponentIn_eq_image hx] at h ⊢
  exact ⟨⟨y, hy⟩, isClosed_connectedComponent.closure_subset
    (closure_subtype.mpr h), rfl⟩

private theorem chainRadius_mono {A B : Set ℂ} (hA : IsChainDomain A)
    (hB : IsChainDomain B) (hsub : A ⊆ B) :
    conformalRadius A 0 ≤ conformalRadius B 0 := by
  have hm : MapsTo id (connectedComponentIn A 0) (connectedComponentIn B (id 0)) :=
    fun _ hz => connectedComponentIn_mono _ hsub hz
  have hd : HolomorphicOn (connectedComponentIn A 0) id :=
    ⟨(chainComponent_eq hA).symm ▸ hA.1, fun _ _ => differentiableAt_id⟩
  simpa using conformalRadius_comp_le (chain_riemann hA) (chain_riemann hB) hd hm

private theorem continuous_circle_green {V : Set ℂ} (hV : IsChainDomain V)
    {f : ℂ → ℂ} (hf : HolomorphicOn unitDisk f) (hfi : InjOn f unitDisk)
    (h0 : f 0 = 0) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    ContinuousOn (G V 0 ∘ f) (sphere 0 t) := by
  intro z hz
  have hzD := closedBall_subset_unit ht.2 (sphere_subset_closedBall hz)
  have hne : f z ≠ 0 := fun h => mem_sphere_ne_zero ht.1 hz (hfi hzD disk_zero (h.trans h0.symm))
  exact ((planeGreen_continuousAt hV hne).comp ((hf.2 z hzD).continuousAt)).continuousWithinAt

theorem chainTruncationComparison : chainTruncationComparison_type := by
  intro n Ω U hΩ hU r K h t hr hK hh hJ ht
  dsimp only
  let L := K + h
  have hL : L ∈ Icc 0 (chainEndTime Ω) := step_time hK hh hJ
  have hle : K ≤ L := by dsimp [L]; linarith
  have hUK := (hU.2.1 K hK).1
  have hUL := (hU.2.1 L hL).1
  let C := chainTruncatedComponent U r K
  let C' := chainTruncatedComponent U r L
  let D := chainTruncatedDisk U r K
  let D' := chainTruncatedDisk U r L
  have hC : IsChainDomain C := truncatedComponent_domain hr hUK
  have hC' : IsChainDomain C' := truncatedComponent_domain hr hUL
  have hD : IsChainDomain D := truncatedDisk_domain hr hUK
  have hD' : IsChainDomain D' := truncatedDisk_domain hr hUL
  have hsub : C' ⊆ C := truncatedComponent_antitone hU r hK hL hle
  have hmono := chainRadius_mono hC' hC hsub
  let I := chainTransition U K L
  obtain ⟨hI, hmI, hiI, h0I⟩ := chain_transition_data hUK hUL (hU.1 hK hL hle)
  have hcont := continuous_circle_green hD hI hiI h0I ht
  have hmean := chainInnerTransitionGreenMean hΩ hU hK hh hJ ht
  change (∫ z, G unitDisk 0 z ∂(riemannCircleMeasure I t : Measure ℂ)) = _ at hmean
  refine ⟨Real.log_nonneg ((le_div_iff₀ (conformalRadius_pos (chain_riemann hC'))).2
    (by simpa using hmono)), ?_, ?_⟩
  · change Real.log (conformalRadius C 0 / conformalRadius C' 0) ≤
      ∫ z, G D 0 z ∂(riemannCircleMeasure I t : Measure ℂ)
    rw [circleIntegral_eq hI ht (green_measurable_of_domain hD).stronglyMeasurable]
    let data := G D 0 ∘ I
    let p := Specs.D12Complex.Ch13.DiskDirichlet.closedPoissonIntegral_value t data
    obtain ⟨hcp, hhp, hbp, _⟩ := DiskDirichlet.closedPoissonIntegral_solution t data ht.1 hcont
    change EqOn p data (sphere 0 t) at hbp
    have hp0 : Real.circleAverage data 0 t = p 0 := by
      rw [Real.circleAverage_congr_sphere (by simpa only [abs_of_pos ht.1] using hbp.symm)]
      exact closed_disk_mean ht.1 hcp hhp
    have hpNonneg : ∀ z ∈ closedBall 0 t, 0 ≤ p z := by
      intro z hz
      by_cases hz' : z ∈ ball 0 t
      · have hne := bounded_harmonic_le_boundary isClosed_closedBall ball_subset_closedBall
          isBounded_ball (harmonic_sub_on
            ((harmonicOn_iff_harmonicOnNhd _ _ isOpen_ball).mpr (harmonicOnNhd_const (0 : ℝ))) hhp)
          (continuousOn_const.sub hcp) (fun w hw => by
            rw [frontier_ball (0 : ℂ) ht.1.ne'] at hw
            rw [zero_sub, neg_nonpos]
            change 0 ≤ p w
            rw [hbp hw]
            exact planeGreen_nonneg hD _) z hz'
        linarith
      · have hs : z ∈ sphere 0 t := mem_sphere.mpr
          (le_antisymm (mem_closedBall.mp hz) (not_lt.mp (mt mem_ball.mpr hz')))
        rw [hbp hs]
        exact planeGreen_nonneg hD _
    let ψ := chainInverseChart U L
    let R := fun z => greenRegular C z - greenRegular C' z
    let E := D' ∩ ball (0 : ℂ) t
    have hEopen : IsOpen E := hD'.1.inter isOpen_ball
    have hEball : E ⊆ ball 0 t := inter_subset_right
    have hED : E ⊆ unitDisk := inter_subset_left.trans (truncatedDisk_subset hUL)
    have hψ := (chain_pair hUL).1
    have hψC : MapsTo ψ E C' := fun z hz =>
      (truncatedDisk_mem hUL (hED hz)).mp hz.1
    have hR := harmonic_sub_on (restrict_harmonic (harmonic_greenRegular hC) hC'.1 hsub)
      (harmonic_greenRegular hC')
    have hhR : HarmonicOn E (R ∘ ψ) := harmonic_pullback _ _ _ _ hR
      ⟨hEopen, fun z hz => hψ.2 z (hED hz)⟩ hψC
    have hcontR : ContinuousOn (R ∘ ψ) (closedBall 0 t) :=
      ((continuous_greenRegular hC).sub (continuous_greenRegular hC')).comp_continuousOn
        ((continuousOn_holomorphic hψ).mono (closedBall_subset_unit ht.2))
    have hbound : ∀ z ∈ frontier E, (R ∘ ψ) z - p z ≤ 0 := by
      intro z hz
      have hzCl := frontier_subset_closure hz
      have hzB := closure_minimal (hEball.trans ball_subset_closedBall) isClosed_closedBall hzCl
      have hzD := closedBall_subset_unit ht.2 hzB
      have hznE : z ∉ E := by exact fun he => hz.2 (hEopen.interior_eq.symm ▸ he)
      have hzn : z ≠ 0 := fun he => hznE (he ▸ ⟨hD'.2.2.2, mem_ball_self ht.1⟩)
      have hψn : ψ z ≠ 0 := by
        intro he
        exact hzn ((chain_pair hUL).2.2.2.2.1.injOn hzD disk_zero
          (he.trans (chain_inverse_zero hUL).symm))
      have hRz : (R ∘ ψ) z = G C 0 (ψ z) - G C' 0 (ψ z) := by
        simp only [Function.comp_apply, R, greenRegular, ite_eq_right hψn]
        ring
      have htransport : G D 0 (I z) = G C 0 (ψ z) := by
        rw [truncatedGreen_transport hr hUK (hmI hzD)]
        exact congrArg (G C 0) ((chain_pair hUK).2.2.2.2.2
          (hU.1 hK hL hle ((chain_pair hUL).2.2.1 hzD)))
      rw [hRz]
      by_cases hs : z ∈ sphere 0 t
      · rw [hbp hs]
        change G C 0 (ψ z) - G C' 0 (ψ z) - G D 0 (I z) ≤ 0
        rw [htransport]
        linarith [planeGreen_nonneg hC' (ψ z)]
      · have hzOpen : z ∈ ball 0 t := mem_ball.mpr
          (lt_of_le_of_ne (mem_closedBall.mp hzB) (fun he => hs (mem_sphere.mpr he)))
        have hψCl : ψ z ∈ closure C' := closure_mono (image_subset_iff.mpr hψC)
          (mem_closure_image (show ContinuousAt ψ z from (hψ.2 z hzD).continuousAt) hzCl)
        have hnC : ψ z ∉ C := by
          intro hc
          have hCut : ψ z ∈ U L ∩ disk 0 (r / 2) :=
            ⟨(chain_pair hUL).2.2.1 hzD, (connectedComponentIn_subset _ _ hc).2⟩
          have hzeroCut : (0 : ℂ) ∈ U L ∩ disk 0 (r / 2) :=
            ⟨hUL.2.2.2, mem_ball_self (by positivity)⟩
          exact hznE ⟨(truncatedDisk_mem hUL hzD).mpr
            (component_of_mem_closure hzeroCut hCut hψCl), hzOpen⟩
        rw [planeGreen_zero ((chainComponent_eq hC).symm ▸ hnC)]
        linarith [planeGreen_nonneg hC' (ψ z), hpNonneg z hzB]
    have hresult := bounded_harmonic_le_boundary isClosed_closedBall
      (hEball.trans ball_subset_closedBall) (isBounded_ball.subset hEball)
      (harmonic_sub_on hhR (restrict_harmonic hhp hEopen hEball)) (hcontR.sub hcp)
      hbound 0 ⟨hD'.2.2.2, mem_ball_self ht.1⟩
    change Real.log (conformalRadius C 0 / conformalRadius C' 0) ≤
      Real.circleAverage data 0 t
    rw [Real.log_div (conformalRadius_pos (chain_riemann hC)).ne'
      (conformalRadius_pos (chain_riemann hC')).ne', hp0]
    simpa [Function.comp_apply, R, ψ, chain_inverse_zero hUL, greenRegular,
      sub_nonpos] using hresult
  · change (∫ z, G D 0 z ∂(riemannCircleMeasure I t : Measure ℂ)) ≤ _
    rw [← hmean, circleIntegral_eq hI ht (green_measurable_of_domain hD).stronglyMeasurable,
      circleIntegral_eq hI ht (green_measurable_of_domain unitDisk_domain).stronglyMeasurable]
    exact Real.circleAverage_mono (hcont.circleIntegrable ht.1.le)
      ((continuous_circle_green unitDisk_domain hI hiI h0I ht).circleIntegrable ht.1.le)
      (fun z _ => planeGreen_mono (chain_riemann hD) (chain_riemann unitDisk_domain)
        (truncatedDisk_subset hUK))

private theorem chain_loss_difference {n : ℕ} {Ω : Fin (n + 1) → Set ℂ}
    {U : ℝ → Set ℂ} (hΩ : IsFiniteDomainChain Ω) (hU : IsChainInterpolation Ω U)
    {r K h : ℝ} (hr : 0 < r) (hK : K ∈ Icc 0 (chainEndTime Ω)) (hh : 0 < h)
    (hJ : h ≤ chainEndTime Ω - K) :
    chainTruncationLoss U r K - chainTruncationLoss U r (K+h) =
      h - Real.log (conformalRadius (chainTruncatedComponent U r K) 0 /
        conformalRadius (chainTruncatedComponent U r (K+h)) 0) := by
  have hL := step_time hK hh hJ
  have hr0 : 0 < chainInitialRadius Ω := conformalRadius_pos (chain_riemann (hΩ.2 0))
  have hcr (j : ℝ) (hj : j ∈ Icc 0 (chainEndTime Ω)) :
      Real.log (conformalRadius (U j) 0) = Real.log (chainInitialRadius Ω) - j := by
    have he : conformalRadius (U j) 0 = chainInitialRadius Ω * Real.exp (-j) :=
      (hU.2.1 j hj).2
    rw [he, Real.log_mul hr0.ne' (Real.exp_ne_zero _), Real.log_exp]
    ring
  have hKp := conformalRadius_pos (chain_riemann (hU.2.1 K hK).1)
  have hLp := conformalRadius_pos (chain_riemann (hU.2.1 (K+h) hL).1)
  have hCp := conformalRadius_pos (chain_riemann (truncatedComponent_domain hr (hU.2.1 K hK).1))
  have hC'p := conformalRadius_pos (chain_riemann (truncatedComponent_domain hr (hU.2.1 (K+h) hL).1))
  change Real.log (conformalRadius (U K) 0 / conformalRadius (chainTruncatedComponent U r K) 0) -
    Real.log (conformalRadius (U (K+h)) 0 / conformalRadius (chainTruncatedComponent U r (K+h)) 0) = _
  rw [Real.log_div hKp.ne' hCp.ne', Real.log_div hLp.ne' hC'p.ne',
    Real.log_div hCp.ne' hC'p.ne', hcr K hK, hcr _ hL]
  ring

theorem chainTruncationLoss_step : chainTruncationLoss_step_type := by
  intro n Ω U hΩ hU r K h hr hK hh hJ
  rw [chain_loss_difference hΩ hU hr hK hh hJ]
  let d := Real.log (conformalRadius (chainTruncatedComponent U r K) 0 /
      conformalRadius (chainTruncatedComponent U r (K+h)) 0)
  have bound (t : ℝ) (ht : t ∈ Ioo 0 1) : 0 ≤ d ∧ d ≤ h - Real.log t := by
    obtain ⟨h0, hm, hm'⟩ := chainTruncationComparison hΩ hU hr hK hh hJ ht
    exact ⟨h0, hm.trans hm'⟩
  change h - d ∈ Icc 0 h
  refine ⟨?_, sub_le_self _ (bound (1/2) (by norm_num)).1⟩
  by_contra! hn
  have ht : Real.exp ((h-d)/2) ∈ Ioo 0 1 :=
    ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (by linarith)⟩
  have hb := (bound _ ht).2
  rw [Real.log_exp] at hb
  linarith

/-- The logarithmic loss is nonnegative throughout the parameter interval. -/
theorem chainTruncationLoss_nonneg {n : ℕ} {Ω : Fin (n + 1) → Set ℂ}
    {U : ℝ → Set ℂ} (hU : IsChainInterpolation Ω U) {r K : ℝ}
    (hr : 0 < r) (hK : K ∈ Icc 0 (chainEndTime Ω)) : 0 ≤ chainTruncationLoss U r K := by
  have hUK := (hU.2.1 K hK).1
  have hC := truncatedComponent_domain hr hUK
  exact Real.log_nonneg ((le_div_iff₀ (conformalRadius_pos (chain_riemann hC))).mpr
    (by simpa using chainRadius_mono hC hUK (truncatedComponent_subset U r K)))

/-- The finite-step bound gives monotonicity and the Lipschitz constant on the closed interval. -/
theorem chainTruncationLoss_antitone_lipschitz {n : ℕ} {Ω : Fin (n + 1) → Set ℂ}
    {U : ℝ → Set ℂ} (hΩ : IsFiniteDomainChain Ω) (hU : IsChainInterpolation Ω U)
    {r : ℝ} (hr : 0 < r) :
    AntitoneOn (chainTruncationLoss U r) (Icc 0 (chainEndTime Ω)) ∧
      LipschitzOnWith 1 (chainTruncationLoss U r) (Icc 0 (chainEndTime Ω)) := by
  let f := chainTruncationLoss U r
  have ordered {K L : ℝ} (hK : K ∈ Icc 0 (chainEndTime Ω))
      (hL : L ∈ Icc 0 (chainEndTime Ω)) (hle : K ≤ L) :
      f K - f L ∈ Icc 0 (L - K) := by
    rcases hle.eq_or_lt with rfl | hlt
    · simp
    · have he : K + (L - K) = L := by ring
      have hs := chainTruncationLoss_step hΩ hU hr hK (sub_pos.mpr hlt)
        (sub_le_sub_right hL.2 K)
      rwa [he] at hs
  refine ⟨fun K hK L hL hle => sub_nonneg.mp (ordered hK hL hle).1, ?_⟩
  apply LipschitzOnWith.of_dist_le_mul
  have hd {K L : ℝ} (hK : K ∈ Icc 0 (chainEndTime Ω))
      (hL : L ∈ Icc 0 (chainEndTime Ω)) (hle : K ≤ L) :
      dist (f K) (f L) ≤ dist K L := by
    rw [Real.dist_eq, Real.dist_eq, abs_of_nonneg (ordered hK hL hle).1,
      abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]
    exact (ordered hK hL hle).2
  intro K hK L hL
  simp only [NNReal.coe_one, one_mul]
  rcases le_total K L with hle | hle
  · exact hd hK hL hle
  · rw [dist_comm K L, dist_comm (f K) (f L)]
    exact hd hL hK hle

private theorem circleMeasure_ae_image_sphere {I : ℂ → ℂ} (hI : HolomorphicOn unitDisk I)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    ∀ᵐ z ∂(riemannCircleMeasure I t : Measure ℂ), z ∈ I '' sphere (0 : ℂ) t := by
  have hcp : IsCompact (I '' sphere (0 : ℂ) t) :=
    (isCompact_sphere _ _).image_of_continuousOn
      ((continuousOn_holomorphic hI).mono ((sphere_subset_closedBall).trans (closedBall_subset_unit ht.2)))
  rw [riemannCircleMeasure, Specs.YeChenExp.CHarmonicBoundary.riemannCircleMeasure,
    ProbabilityMeasure.toMeasure_map,
    ae_map_iff (continuousOn_univ.mp (circle_map_continuousOn hI ht)).measurable.aemeasurable
      (p := fun z => z ∈ I '' sphere (0 : ℂ) t) hcp.measurableSet]
  exact Eventually.of_forall (fun θ => mem_image_of_mem _ (circleMap_mem_sphere _ ht.1.le θ))

private theorem circleMeasure_integrable_green {I : ℂ → ℂ} (hI : HolomorphicOn unitDisk I)
    (hInj : InjOn I unitDisk) (hI0 : I 0 = 0)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) {V : Set ℂ} (hV : IsChainDomain V) :
    Integrable (G V 0) (riemannCircleMeasure I t : Measure ℂ) := by
  have hcp : IsCompact (I '' sphere (0 : ℂ) t) :=
    (isCompact_sphere _ _).image_of_continuousOn
      ((continuousOn_holomorphic hI).mono ((sphere_subset_closedBall).trans (closedBall_subset_unit ht.2)))
  have hc : ContinuousOn (G V 0) (I '' sphere (0 : ℂ) t) := by
    rintro z ⟨w, hw, rfl⟩
    have hwD := closedBall_subset_unit ht.2 (sphere_subset_closedBall hw)
    have hne : I w ≠ 0 := fun h =>
      mem_sphere_ne_zero ht.1 hw (hInj hwD disk_zero (h.trans hI0.symm))
    exact (planeGreen_continuousAt hV hne).continuousWithinAt
  have hi := hc.integrableOn_compact (μ := (riemannCircleMeasure I t : Measure ℂ)) hcp
  rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem (circleMeasure_ae_image_sphere hI ht)] at hi

private theorem step_inner_radius {h : ℝ} (hh : 0 < h) : Real.exp (-(h ^ 2)) ∈ Ioo (0 : ℝ) 1 :=
  ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (neg_neg_of_pos (pow_pos hh 2))⟩

private theorem step_mass {n : ℕ} {Ω : Fin (n + 1) → Set ℂ}
    {U : ℝ → Set ℂ} (hΩ : IsFiniteDomainChain Ω) (hU : IsChainInterpolation Ω U)
    {K h : ℝ} (hK : K ∈ Icc 0 (chainEndTime Ω)) (hh : 0 < h)
    (hJ : h ≤ chainEndTime Ω - K) :
    (∫ z, G unitDisk 0 z ∂(chainInnerTransitionMeasure U K h (Real.exp (-(h ^ 2))) :
      Measure ℂ)) = h + h ^ 2 := by
  rw [chainInnerTransitionGreenMean hΩ hU hK hh hJ (step_inner_radius hh), Real.log_exp, sub_neg_eq_add]

theorem chainTruncationStepMeasure_probability : chainTruncationStepMeasure_probability_type := by
  intro n Ω U hΩ hU K h hK hh hJ
  let t := Real.exp (-(h ^ 2))
  let μ := (chainInnerTransitionMeasure U K h t : Measure ℂ)
  have hL := step_time hK hh hJ
  obtain ⟨hI, _, hInj, hI0⟩ := chain_transition_data (hU.2.1 K hK).1
    (hU.2.1 (K+h) hL).1 (hU.1 hK hL (by linarith))
  have hp : 0 < h + h ^ 2 := by positivity
  have hgi : Integrable (G unitDisk 0) μ :=
    circleMeasure_integrable_green hI hInj hI0 (step_inner_radius hh) unitDisk_domain
  constructor
  change (μ.withDensity (fun z => ENNReal.ofReal (G unitDisk 0 z / (h + h ^ 2)))) univ = 1
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (hgi.div_const _)
      (Eventually.of_forall (fun z => div_nonneg (planeGreen_nonneg unitDisk_domain z) hp.le)),
    integral_div, step_mass hΩ hU hK hh hJ, div_self hp.ne', ENNReal.ofReal_one]

theorem chainTruncationLoss_differenceQuotient : chainTruncationLoss_differenceQuotient_type := by
  intro n Ω U hΩ hU r K h hr hK hh hJ
  let t := Real.exp (-(h ^ 2))
  let μ := (chainInnerTransitionMeasure U K h t : Measure ℂ)
  let D := chainTruncatedDisk U r K
  have hK' := (hU.2.1 K hK).1
  have hL := step_time hK hh hJ
  obtain ⟨hI, hm, hi, hI0⟩ := chain_transition_data hK'
    (hU.2.1 (K+h) hL).1 (hU.1 hK hL (by linarith))
  have ht : t ∈ Ioo 0 1 := step_inner_radius hh
  have hp : 0 < h + h ^ 2 := by positivity
  have hae : ∀ᵐ z ∂μ, z ∈ unitDisk ∧ z ≠ 0 := by
    filter_upwards [circleMeasure_ae_image_sphere hI ht] with z hz
    rcases hz with ⟨w, hw, rfl⟩
    have hwD := closedBall_subset_unit ht.2 (sphere_subset_closedBall hw)
    exact ⟨hm hwD, fun he => mem_sphere_ne_zero ht.1 hw
      (hi hwD disk_zero (he.trans hI0.symm))⟩
  have hmDensity : Measurable (fun z => ENNReal.ofReal (G unitDisk 0 z / (h + h ^ 2))) :=
    ((green_measurable_of_domain unitDisk_domain).div_const _).ennreal_ofReal
  have hweighted :
      (∫ z, chainFractionalGreenLoss U r K z ∂chainTruncationStepMeasure U K h) =
        ((h + h ^ 2) - ∫ z, G D 0 z ∂μ) / (h + h ^ 2) := by
    change (∫ z, chainFractionalGreenLoss U r K z
      ∂μ.withDensity (fun z => ENNReal.ofReal (G unitDisk 0 z / (h + h ^ 2)))) = _
    rw [integral_withDensity_eq_integral_toReal_smul hmDensity
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    have he : ∀ᵐ z ∂μ, (ENNReal.ofReal (G unitDisk 0 z / (h + h ^ 2))).toReal •
        chainFractionalGreenLoss U r K z = (G unitDisk 0 z - G D 0 z) / (h + h ^ 2) := by
      filter_upwards [hae] with z hz
      have hg := (diskGreen_pos hz.1 hz.2).ne'
      have hfrac : chainFractionalGreenLoss U r K z = 1 - G D 0 z / G unitDisk 0 z :=
        fractionalLoss_eq hz.2
      rw [hfrac, ENNReal.toReal_ofReal (div_nonneg
        (planeGreen_nonneg unitDisk_domain z) hp.le), smul_eq_mul]
      field_simp
    have hi₁ : Integrable (G unitDisk 0) μ :=
      circleMeasure_integrable_green hI hi hI0 ht unitDisk_domain
    have hi₂ : Integrable (G D 0) μ :=
      circleMeasure_integrable_green hI hi hI0 ht (truncatedDisk_domain hr hK')
    have hmass : (∫ z, G unitDisk 0 z ∂μ) = h + h ^ 2 := step_mass hΩ hU hK hh hJ
    rw [integral_congr_ae he, integral_div, integral_sub hi₁ hi₂, hmass]
  rw [hweighted, chain_loss_difference hΩ hU hr hK hh hJ]
  have hc := (chainTruncationComparison hΩ hU hr hK hh hJ ht).2.1
  change Real.log (conformalRadius (chainTruncatedComponent U r K) 0 /
      conformalRadius (chainTruncatedComponent U r (K+h)) 0) ≤ ∫ z, G D 0 z ∂μ at hc
  have hcalc : (1 + h) * ((h + h ^ 2 - ∫ z, G D 0 z ∂μ) / (h + h ^ 2)) - h =
      (h - ∫ z, G D 0 z ∂μ) / h := by
    field_simp
    ring
  change (1 + h) * ((h + h ^ 2 - ∫ z, G D 0 z ∂μ) / (h + h ^ 2)) - h ≤ _
  rw [hcalc]
  exact div_le_div_of_nonneg_right (sub_le_sub_left hc _) hh.le

private theorem biholomorphicPair_image {A B V : Set ℂ} {f g : ℂ → ℂ}
    (hp : BiholomorphicPair A B f g) (hV : IsOpen V) (hVA : V ⊆ A) :
    BiholomorphicPair V (f '' V) f g := by
  have he : f '' V = B ∩ g ⁻¹' V := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨hp.2.2.1 (hVA hw), by simpa only [mem_preimage, hp.2.2.2.2.1 (hVA hw)] using hw⟩
    · rintro ⟨hz, hzV⟩
      exact ⟨g z, hzV, hp.2.2.2.2.2 hz⟩
  have hO : IsOpen (f '' V) := he.symm ▸ (continuousOn_holomorphic hp.2.1).isOpen_inter_preimage
    hp.2.1.1 hV
  have hsub : f '' V ⊆ B := fun z hz => (he ▸ hz).1
  refine ⟨⟨hV, fun z hz => hp.1.2 z (hVA hz)⟩, ⟨hO, fun z hz => hp.2.1.2 z (hsub hz)⟩,
    fun _ hz => mem_image_of_mem _ hz, ?_, fun _ hz => hp.2.2.2.2.1 (hVA hz),
    fun z hz => hp.2.2.2.2.2 (hsub hz)⟩
  intro z hz
  exact (he ▸ hz).2

private theorem transition_ball_pair {U : ℝ → Set ℂ} {K L t : ℝ}
    (hK : IsChainDomain (U K)) (hL : IsChainDomain (U L)) (hsub : U L ⊆ U K)
    (ht : t < 1) :
    BiholomorphicPair (ball (0 : ℂ) t) (chainTransition U K L '' ball 0 t)
      (chainTransition U K L) (chainChart U L ∘ chainInverseChart U K) := by
  have hchart := biholomorphicPair_image (ClassicalDomains.biholomorphicPair_symm (chain_pair hK))
    hL.1 hsub
  have hp := ClassicalDomains.biholomorphicPair_comp (chain_pair hL) hchart
  exact biholomorphicPair_image hp isOpen_ball (ball_subset_closedBall.trans (closedBall_subset_unit ht))

private theorem transition_image_closure {I : ℂ → ℂ} (hI : HolomorphicOn unitDisk I)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    closure (I '' ball (0 : ℂ) t) = I '' closedBall 0 t := by
  have hclosed : IsClosed (I '' closedBall (0 : ℂ) t) :=
    ((isCompact_closedBall _ _).image_of_continuousOn
      ((continuousOn_holomorphic hI).mono (closedBall_subset_unit ht.2))).isClosed
  refine (closure_minimal (image_mono ball_subset_closedBall) hclosed).antisymm ?_
  rintro _ ⟨z, hz, rfl⟩
  exact mem_closure_image ((hI.2 z (closedBall_subset_unit ht.2 hz)).continuousAt)
    ((closure_ball (0 : ℂ) ht.1.ne').symm ▸ hz)

theorem chainInnerTransitionGeometry : chainInnerTransitionGeometry_type := by
  intro n Ω U hΩ hU K h t hK hh hJ ht
  let I := chainTransition U K (K+h)
  let W := chainInnerTransitionDomain U K h t
  have hL := step_time hK hh hJ
  have hUK := (hU.2.1 K hK).1
  have hUL := (hU.2.1 (K+h) hL).1
  have hsub := hU.1 hK hL (show K ≤ K+h by linarith)
  obtain ⟨hI, hIm, hIi, hI0⟩ := chain_transition_data hUK hUL hsub
  have hp := transition_ball_pair hUK hUL hsub ht.2
  have hcl : closure W = I '' closedBall 0 t := transition_image_closure hI ht
  have hwD : closure W ⊆ unitDisk := hcl.symm ▸ image_subset_iff.mpr
    (hIm.mono_left (closedBall_subset_unit ht.2))
  have hW0 : (0 : ℂ) ∈ W := hI0 ▸ mem_image_of_mem I (mem_ball_self ht.1)
  have hW : IsChainDomain W := by
    have hS : IsSimplyConnected (ball (0 : ℂ) t) := ball_simplyConnected 0 ht.1
    let e := PlanarEquivalences.biholomorphicPairHomeomorph hp
    refine ⟨hp.2.1.1, e.toHomotopyEquiv.simplyConnectedSpace_iff.mp hS, ?_, hW0⟩
    intro he
    exact unitDisk_domain.2.2.1 (eq_univ_of_univ_subset
      (he ▸ subset_closure.trans hwD))
  refine ⟨hW, hwD, ?_, ?_⟩
  · have hb := ClassicalDomains.disk_biholomorphicPair 0 t ht.1
    have hscaled := ClassicalDomains.biholomorphicPair_comp
      (ClassicalDomains.biholomorphicPair_symm hb) hp
    let s : ℂ → ℂ := fun w => (t : ℂ) * w
    have hpsi : (I ∘ s) 0 = 0 := by simpa [s] using hI0
    have heDisk : D12Complex.unitDisk = unitDisk := by
      change D12Complex.unitDisk = ball (0 : ℂ) 1
      ext z
      simp [D12Complex.unitDisk, mem_ball, dist_zero_right]
    rw [heDisk] at hscaled
    have hsEq : (fun w : ℂ => 0 + (t : ℂ) * w) = s := by
      funext w
      exact zero_add _
    rw [hsEq] at hscaled
    have hscaled' : ∃ g, BiholomorphicPair unitDisk W (I ∘ s) g := ⟨_, hscaled⟩
    obtain ⟨g, hg⟩ := hscaled'
    have hgc : BiholomorphicPair unitDisk (connectedComponentIn W 0) (I ∘ s) g := by
      rw [chainComponent_eq hW]
      exact hg
    rw [conformalRadius_eq_norm_deriv (chain_riemann hW) hgc hpsi]
    have hd : HasDerivAt s (t : ℂ) 0 := by
      simpa only [s, mul_one, id_eq] using (hasDerivAt_id (0 : ℂ)).const_mul (t : ℂ)
    have hIo : HasDerivAt I (deriv I 0) (s 0) := by
      simpa [s] using (hI.2 0 disk_zero).hasDerivAt
    have he : deriv (I ∘ s) 0 = deriv I 0 * (t : ℂ) := (hIo.comp 0 hd).deriv
    rw [he, norm_mul, show deriv I 0 = (↑(Real.exp (-h)) : ℂ) by
      simpa [I] using chain_transition_deriv hΩ hU hK hL,
      Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _), abs_of_pos ht.1, mul_comm]
  · apply Measure.support_subset_of_isClosed isClosed_frontier
    filter_upwards [circleMeasure_ae_image_sphere hI ht] with z hz
    rcases hz with ⟨w, hw, rfl⟩
    refine ⟨hcl.symm ▸ mem_image_of_mem I (sphere_subset_closedBall hw), ?_⟩
    intro hw'
    have hwW : I w ∈ W := interior_subset hw'
    obtain ⟨y, hy, hey⟩ := hwW
    have hEq := hIi (closedBall_subset_unit ht.2 (ball_subset_closedBall hy))
      (closedBall_subset_unit ht.2 (sphere_subset_closedBall hw)) hey
    exact (ne_of_lt (mem_ball.mp (hEq ▸ hy))) (mem_sphere.mp hw)

/-- The pushed-forward angular measure represents evaluation at the center. -/
theorem chainInnerTransitionMeasure_harmonic
    {n : ℕ} {Ω : Fin (n + 1) → Set ℂ} {U : ℝ → Set ℂ} (hU : IsChainInterpolation Ω U)
    {K h t : ℝ} (hK : K ∈ Icc 0 (chainEndTime Ω)) (hh : 0 < h)
    (hJ : h ≤ chainEndTime Ω - K) (ht : t ∈ Ioo 0 1) {u : ℂ → ℝ}
    (hc : ContinuousOn u (closure (chainInnerTransitionDomain U K h t)))
    (hu : HarmonicOn (chainInnerTransitionDomain U K h t) u) :
    (∫ z, u z ∂(chainInnerTransitionMeasure U K h t : Measure ℂ)) = u 0 := by
  let I := chainTransition U K (K+h)
  let W := chainInnerTransitionDomain U K h t
  have hL := step_time hK hh hJ
  have hUK := (hU.2.1 K hK).1
  have hUL := (hU.2.1 (K+h) hL).1
  have hsub := hU.1 hK hL (show K ≤ K+h by linarith)
  obtain ⟨hI, _, _, hI0⟩ := chain_transition_data hUK hUL hsub
  have hcl : closure W = I '' closedBall 0 t := transition_image_closure hI ht
  have hm : MapsTo I (closedBall 0 t) (closure W) :=
    fun _ hz => hcl.symm ▸ mem_image_of_mem I hz
  obtain ⟨g, hg⟩ := (⟨_, hc.domRestrict⟩ : C(closure W, ℝ)).exists_restrict_eq isClosed_closure
  have he : EqOn g u (closure W) := fun z hz => congrArg (fun f : C(closure W, ℝ) => f ⟨z, hz⟩) hg
  change (∫ z, u z ∂(riemannCircleMeasure I t : Measure ℂ)) = _
  rw [integral_congr_ae ((circleMeasure_ae_image_sphere hI ht).mono (fun z hz => by
    obtain ⟨w, hw, rfl⟩ := hz
    exact (he (hm (sphere_subset_closedBall hw))).symm)),
    circleIntegral_eq hI ht g.continuous.stronglyMeasurable]
  have heBoundary : EqOn (g ∘ I) (u ∘ I) (sphere 0 |t|) := by
    rw [abs_of_pos ht.1]
    exact fun _ hz => he (hm (sphere_subset_closedBall hz))
  rw [Real.circleAverage_congr_sphere heBoundary]
  have hp := transition_ball_pair hUK hUL hsub ht.2
  rw [closed_disk_mean ht.1 (hc.comp
    ((continuousOn_holomorphic hI).mono (closedBall_subset_unit ht.2)) hm)
    (harmonic_pullback W (ball 0 t) u I hu hp.1 hp.2.2.1)]
  exact congrArg u hI0

end YeChenExp
