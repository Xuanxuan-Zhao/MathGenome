import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.TrRadialClear
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiProfileArea
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiRadialWeight
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.TrRadialEst
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Batteries.Tactic.OpenPrivate

noncomputable section

open Filter Set Metric MeasureTheory
open scoped Topology ENNReal Real Interval

namespace YeChenII

open DiskSpec RatdefsSpec HistorySpec LimitSpec HiRescaledSpec HiRadialDataSpec
open HiProfileSpec HiProfileCountSpec HiProfileAreaSpec TrRadialClearSpec

open private profileRepresentative_spec finite_history_labels goodSet_measurable
  measurable_radialLogDenominator from MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiProfileArea
open private radial_profile_univalent radial_profile_nonzero from MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiProfileCount
open private moving_plane_limit from MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiProfile
open private norm_radialPoint radialPoint_mem_disk radialPoint_periodic sliceMass sliceEnergy
  measurable_sliceMass sliceMass_integral_bound periodic_ae_of_period
  from MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiRadialWeight

/-- The indicator of infinite energy has zero weighted area. Its radial slice
therefore has measure zero for almost every direction. -/
private theorem ae_radial_energy_finite {E : ℂ → ℝ≥0∞} (hE : Measurable E)
    (hf : (∫⁻ z in unitDisk, E z * radialBoundaryWeight z) < ⊤) :
    ∀ᵐ θ : ℝ ∂volume, ∀ᵐ r ∂volume.restrict (Ioo (1 / 2 : ℝ) 1),
      E (radialPoint r θ) < ⊤ := by
  have hz := ae_lt_top (hE.mul (Real.continuous_sqrt.measurable.comp
    (measurable_const.sub continuous_norm.measurable)).ennreal_ofReal) hf.ne
  have hz' : ∀ᵐ z ∂volume.restrict unitDisk, E z < ⊤ := by
    filter_upwards [hz, ae_restrict_mem (μ := volume) (s := unitDisk)
      Metric.isOpen_ball.measurableSet] with z hfin hzd
    have hzn : ‖z‖ < 1 := by
      change z ∈ Metric.ball 0 1 at hzd
      simpa only [Metric.mem_ball, dist_zero_right] using hzd
    by_contra! htop
    change E z * radialBoundaryWeight z < ⊤ at hfin
    rw [top_le_iff.mp htop, ENNReal.top_mul (by
      exact ne_of_gt (ENNReal.ofReal_pos.mpr (Real.sqrt_pos.2 (sub_pos.2 hzn))))] at hfin
    exact lt_irrefl _ hfin
  let K : ℂ → ℝ := {z ∈ unitDisk | E z = ⊤}.indicator (fun _ => 1)
  have hKm : Measurable K := measurable_const.indicator
    (Metric.isOpen_ball.measurableSet.inter (hE (measurableSet_singleton ⊤)))
  have hKi : unitDisk.indicator K = K := by
    rw [indicator_indicator, inter_eq_right.mpr (show {z ∈ unitDisk | E z = ⊤} ⊆ unitDisk from fun _ hz => hz.1)]
  have hKzero : weightedDiskEnergy K = 0 := by
    unfold weightedDiskEnergy HiRadialWeightSpec.weightedDiskEnergy
    apply lintegral_eq_zero_of_ae_eq_zero
    filter_upwards [hz'] with z h
    simp [K, h.ne]
  have hm := sliceMass_integral_bound (H := K) (hKi.symm ▸ hKm)
  rw [hKi, hKzero, mul_zero, le_zero_iff] at hm
  have ham := (lintegral_eq_zero_iff (measurable_sliceMass hKm)).1 hm
  apply periodic_ae_of_period (T := 2 * π) (a := -π) (by positivity)
  · intro θ
    simp_rw [radialPoint_periodic _ θ]
  · rw [show -π + 2 * π = π by ring, ← restrict_Ioo_eq_restrict_Ioc]
    filter_upwards [ham] with θ hθ
    have hs : Measurable (fun r => ENNReal.ofReal (sliceEnergy K θ r)) := by
      apply Measurable.ennreal_ofReal
      unfold sliceEnergy
      exact ((hKm.comp (by unfold radialPoint HiRadialWeightSpec.radialPoint; fun_prop)).pow_const
        2).mul (Real.continuous_sqrt.measurable.comp (measurable_const.sub measurable_id))
    have hs0 := (lintegral_eq_zero_iff hs).1 hθ
    filter_upwards [hs0, ae_restrict_mem (μ := volume) (s := Ioo (1 / 2 : ℝ) 1)
      measurableSet_Ioo] with r hr hri
    by_contra! htop
    have hmem := radialPoint_mem_disk (θ := θ) (by linarith [hri.1] : 0 ≤ r) hri.2
    have : 0 < √(1 - r) := Real.sqrt_pos.2 (sub_pos.2 hri.2)
    simp [sliceEnergy, K, hmem, top_le_iff.mp htop, not_le_of_gt this] at hr

open private radial_deriv real_deriv_log_norm from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Koebe

private theorem radial_log_bound {P : ℂ → ℂ} (hP : HolomorphicOn unitDisk P)
    (hnz : ∀ z ∈ unitDisk, P z ≠ 0) {β θ : ℝ} (hβ : 0 < β)
    (hhalf : β ≤ ‖P (radialPoint (1 / 2) θ)‖) {H : ℝ → ℝ}
    (hH : IntegrableOn H (Ioo (1 / 2 : ℝ) 1)) (hHn : ∀ r, 0 ≤ H r)
    (hb : ∀ᵐ r ∂volume.restrict (Ioo (1 / 2 : ℝ) 1),
      ‖P (radialPoint r θ)‖ < β →
      1 ≤ ‖deriv P (radialPoint r θ) / P (radialPoint r θ)‖ →
      ‖deriv P (radialPoint r θ) / P (radialPoint r θ)‖ /
        (1 + Real.log (β / ‖P (radialPoint r θ)‖)) ≤ H r)
    {t : ℝ} (ht : t ∈ Ico (1 / 2 : ℝ) 1) :
    β * Real.exp (1 - Real.exp (1 + ∫ r in Ioo (1 / 2 : ℝ) 1, H r)) ≤
      ‖P (radialPoint t θ)‖ := by
  let L := 1 + ∫ r in Ioo (1 / 2 : ℝ) 1, H r
  have hL : 0 ≤ L := by
    have := integral_nonneg (f := H) hHn (μ := volume.restrict (Ioo (1 / 2 : ℝ) 1))
    dsimp [L]; linarith
  by_cases hsmall : ‖P (radialPoint t θ)‖ < β
  · let q := fun r => radialPoint r θ
    let v := fun r => ‖P (q r)‖
    let J := Icc (1 / 2 : ℝ) t
    have hqpos {r : ℝ} (hr : r ∈ J) : q r ∈ unitDisk :=
      radialPoint_mem_disk (θ := θ) (by linarith [hr.1]) (hr.2.trans_lt ht.2)
    have hqc : Continuous q := by
      unfold q radialPoint HiRadialWeightSpec.radialPoint
      fun_prop
    have hpc : ContinuousOn P unitDisk :=
      fun z hz => (hP.2 z hz).continuousAt.continuousWithinAt
    have hvc : ContinuousOn v J := (hpc.comp hqc.continuousOn (fun _ => hqpos)).norm
    -- Integrate from the last crossing of the threshold.
    let A := J ∩ v ⁻¹' {β}
    have hA : IsCompact A := isCompact_Icc.of_isClosed_subset
      (hvc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
    have hAn : A.Nonempty :=
      intermediate_value_Icc' ht.1 hvc ⟨hsmall.le, hhalf⟩
    obtain ⟨a, ha, haMax⟩ := hA.exists_isMaxOn hAn continuous_id.continuousOn
    have hav : v a = β := ha.2
    have hlt {r : ℝ} (hr : r ∈ Ioc a t) : v r < β := by
      by_contra! hnr
      obtain ⟨s, hs, hsv⟩ := intermediate_value_Icc' hr.2
        (hvc.mono (Icc_subset_Icc (ha.1.1.trans hr.1.le) le_rfl)) ⟨hsmall.le, hnr⟩
      exact (not_lt_of_ge (haMax (show s ∈ A from
        ⟨⟨ha.1.1.trans (hr.1.le.trans hs.1), hs.2⟩, hsv⟩))) (hr.1.trans_le hs.1)
    have hle {r : ℝ} (hr : r ∈ Icc a t) : v r ≤ β := by
      rcases hr.1.eq_or_lt with h | h
      · rw [← h, hav]
      · exact (hlt ⟨h, hr.2⟩).le
    have subJ : Icc a t ⊆ J := Icc_subset_Icc ha.1.1 le_rfl
    have hn {r : ℝ} (hr : r ∈ Icc a t) : 0 < 1 + (Real.log β - Real.log (v r)) := by
      have := Real.log_le_log (norm_pos_iff.mpr (hnz _ (hqpos (subJ hr)))) (hle hr)
      linarith
    let D := fun r => deriv P (q r) / P (q r)
    let e := Complex.exp ((θ : ℂ) * Complex.I)
    let W := fun r => 1 + (Real.log β - Real.log (v r))
    let Φ := fun r => Real.log (W r)
    let φ := fun r => -(D r * e).re / W r
    have hder {r : ℝ} (hr : r ∈ Icc a t) : HasDerivAt Φ (φ r) r := by
      have hd := (hP.2 _ (hqpos (subJ hr))).hasDerivAt
      have hdlog := real_deriv_log_norm (radial_deriv (u := e) hd) (hnz _ (hqpos (subJ hr)))
      have hW : HasDerivAt W (-((deriv P (q r) * e / P (q r)).re)) r :=
        (hdlog.const_sub (Real.log β)).const_add 1
      have heq : deriv P (q r) * e / P (q r) = D r * e := by
        dsimp [D]
        ring
      rw [heq] at hW
      change HasDerivAt (Real.log ∘ W) (φ r) r
      simpa only [φ, div_eq_mul_inv, mul_comm] using
        (Real.hasDerivAt_log (hn hr).ne').comp r hW
    have hdc : ContinuousOn D (Icc a t) := by
      have hpD : DifferentiableOn ℂ P unitDisk := fun z hz => (hP.2 z hz).differentiableWithinAt
      have hdP := (hpD.deriv (show IsOpen unitDisk from Metric.isOpen_ball)).continuousOn
      exact (hdP.div hpc hnz).comp hqc.continuousOn (fun _ hr => hqpos (subJ hr))
    have hWc : ContinuousOn W (Icc a t) :=
      continuousOn_const.add (continuousOn_const.sub
        ((hvc.mono subJ).log (fun _ hr => norm_ne_zero_iff.mpr (hnz _ (hqpos (subJ hr))))))
    have hφc : ContinuousOn φ (Icc a t) :=
      ((Complex.continuous_re.comp_continuousOn (hdc.mul continuousOn_const)).neg).div
        hWc (fun _ hr => (hn hr).ne')
    have hint : IntervalIntegrable φ volume a t := hφc.intervalIntegrable_of_Icc ha.1.2
    have hΦ : (∫ r in a..t, φ r) = Φ t - Φ a :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ha.1.2
        (fun _ hr => (hder hr).continuousAt.continuousWithinAt)
        (fun _ hr => hder ⟨hr.1.le, hr.2.le⟩) hint
    have hΦa : Φ a = 0 := by simp [Φ, W, hav]
    have hsub : Ioc a t ⊆ Ioo (1 / 2 : ℝ) 1 :=
      fun _ hr => ⟨ha.1.1.trans_lt hr.1, hr.2.trans_lt ht.2⟩
    have hcmp : φ ≤ᵐ[volume.restrict (Ioc a t)] fun r => 1 + H r := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hb,
        ae_restrict_mem (μ := volume) (s := Ioc a t) measurableSet_Ioc] with r hr hri
      have hwr : 0 < W r := hn ⟨hri.1.le, hri.2⟩
      have hlog : W r = 1 + Real.log (β / v r) := by
        have hv : v r ≠ 0 := norm_ne_zero_iff.mpr (hnz _ (hqpos (subJ ⟨hri.1.le, hri.2⟩)))
        simp [W, Real.log_div hβ.ne' hv]
      have he : ‖e‖ = 1 := Complex.norm_exp_ofReal_mul_I _
      have hφ : φ r ≤ ‖D r‖ / W r := by
        apply div_le_div_of_nonneg_right _ hwr.le
        calc
          _ ≤ |(D r * e).re| := neg_le_abs _
          _ ≤ ‖D r * e‖ := Complex.abs_re_le_norm _
          _ = _ := by rw [norm_mul, he, mul_one]
      by_cases hd : 1 ≤ ‖D r‖
      · rw [hlog] at hφ
        exact hφ.trans ((hr (hlt hri) hd).trans (by linarith [hHn r]))
      · have hw1 : 1 ≤ W r := by
          dsimp [W]
          linarith [Real.log_le_log (norm_pos_iff.mpr (hnz _ (hqpos (subJ ⟨hri.1.le, hri.2⟩)))) (hlt hri).le]
        exact hφ.trans ((div_le_one hwr).2 ((le_of_not_ge hd).trans hw1) |>.trans
          (by linarith [hHn r]))
    rw [intervalIntegral.integral_of_le ha.1.2, hΦa, sub_zero] at hΦ
    have hc : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Ioc a t) := integrableOn_const measure_Ioc_lt_top.ne
    have hmono := setIntegral_mono_ae_restrict
      (intervalIntegrable_iff_integrableOn_Ioc_of_le ha.1.2 |>.1 hint)
      (hc.add (hH.mono_set hsub)) hcmp
    have hvL : Φ t ≤ L := by
      rw [hΦ] at hmono
      change Φ t ≤ ∫ r in Ioc a t, 1 + H r at hmono
      rw [integral_add hc (hH.mono_set hsub)] at hmono
      have hmonoH := setIntegral_mono_set hH (ae_of_all _ hHn) (s := Ioc a t) (Eventually.of_forall fun _ hx => hsub hx)
      simp only [integral_const, MeasurableSet.univ, measureReal_restrict_apply, univ_inter,
        Real.volume_real_Ioc_of_le ha.1.2, smul_eq_mul, mul_one] at hmono
      dsimp [L]
      linarith [ha.1.1, ht.2]
    have hWle : W t ≤ Real.exp L := (Real.log_le_iff_le_exp (hn ⟨ha.1.2, le_rfl⟩)).mp hvL
    have hvl : Real.log β + (1 - Real.exp L) ≤ Real.log (v t) := by
      dsimp [W] at hWle
      linarith
    simpa [Real.exp_add, Real.exp_log hβ, Real.exp_log (norm_pos_iff.mpr (hnz _ (hqpos ⟨ht.1, le_rfl⟩))), v, q, L]
      using Real.exp_le_exp.mpr hvl
  · have he : Real.exp (1 - Real.exp L) ≤ 1 := Real.exp_le_one_iff.mpr
      (sub_nonpos.mpr (Real.one_le_exp_iff.mpr hL))
    exact (mul_le_of_le_one_right hβ.le he).trans (le_of_not_gt hsmall)

variable {d : ℕ} {f : Rat d} {u : FreeUltrafilter} {h : HiRescaledSpec.RescaledHistory f u}

private theorem finite_limit_inner_bound {data : RadialData h} {C : HistoryCriticalPoint f → S → S}
    {β : ℝ} (hinner : ∀ᶠ n in freeFilter u,
      ∀ l, h.startTime ≤ l → l < (h.levels.history n).length → ∀ c z,
        z ∈ closedBall (0 : ℂ) (1 / 2) → 2 * β ≤ ‖radialCriticalPrefix data C n l c z‖)
    {c : HistoryCriticalPoint f} {l : ℕ → ℕ} {P : ℂ → ℂ}
    (hl : IsRadialPastTime h l) (hp : HasRadialFiniteLimit data C c l P)
    {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) (1 / 2)) : 2 * β ≤ ‖P z‖ := by
  let : (freeFilter u).NeBot := u.val.neBot
  have hzu : z ∈ unitDisk := Metric.closedBall_subset_ball (by norm_num) hz
  have hconv : Tendsto (fun n => radialCriticalPrefix data C n (l n) c z) (freeFilter u) (𝓝 (P z)) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    exact (hp.2 {z} isCompact_singleton (singleton_subset_iff.mpr hzu) ε hε).mono
      (fun _ hn => hn z (mem_singleton _))
  exact ge_of_tendsto hconv.norm ((hinner.and hl).mono (fun n hn => hn.1 _ hn.2.1 hn.2.2 c z hz))

private theorem radial_parametrization_bounded {U : ℂ → ℂ} (hU : UnivalentOn unitDisk U) :
    ∀ᵐ θ : ℝ ∂volume, ∃ M : ℕ, 1 ≤ M ∧ ∀ t ∈ Ico (0 : ℝ) 1, ‖U (radialPoint t θ)‖ ≤ M := by
  obtain ⟨C, c, _, _, hest⟩ := radialEstimates
  obtain ⟨_, _, _, ht⟩ := hest U hU
  filter_upwards [ht] with θ hθ
  obtain ⟨m, _, hm, _⟩ := hθ.2 0
  let b := TrRadialEstSpec.dyadicRadius m
  have hb0 : 0 ≤ b := by
    unfold b TrRadialEstSpec.dyadicRadius
    exact sub_nonneg.2 (inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num)))
  have hb1 : b < 1 := by unfold b TrRadialEstSpec.dyadicRadius; simp
  have hu : ContinuousOn (fun t : ℝ => ‖U (radialPoint t θ)‖) (Icc 0 b) := by
    apply ContinuousOn.norm
    exact (show ContinuousOn U unitDisk from fun z hz =>
      (hU.1.2 z hz).continuousAt.continuousWithinAt).comp
      (show Continuous (fun t : ℝ => radialPoint t θ) by
        unfold radialPoint HiRadialWeightSpec.radialPoint; fun_prop).continuousOn
      (fun _ hr => radialPoint_mem_disk (θ := θ) hr.1 (hr.2.trans_lt hb1))
  obtain ⟨s, hs, hsmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hb0) hu
  obtain ⟨M, hM⟩ := exists_nat_ge (max 1 (max ‖U (radialPoint s θ)‖
    (‖U (radialPoint b θ)‖ + C * TrRadialEstSpec.dyadicDerivative U m θ)))
  refine ⟨M, by exact_mod_cast (le_max_left _ _).trans hM, ?_⟩
  intro t ht
  by_cases htb : t ≤ b
  · exact (hsmax ⟨ht.1, htb⟩).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hM))
  · have hmt := hm t (show t ∈ Ico b 1 from ⟨(le_of_not_ge htb), ht.2⟩)
    exact (norm_le_norm_sub_add _ _).trans ((add_le_add hmt le_rfl).trans (by
      rw [add_comm]; exact (le_max_right _ _).trans ((le_max_right _ _).trans hM)))

private theorem radial_profile_clearance (data : RadialData h) (C : HistoryCriticalPoint f → S → S)
    (hh : IsPositiveRescaledHistory h ∨ IsSmallerRescaledHistory h)
    (hC : IsRadialCriticalCoordinates C) (hgap : HasRescaledRelationGap h data.domain)
    {β : ℝ} (hβ : 0 < β)
    (hinner : ∀ᶠ n in freeFilter u,
      ∀ l, h.startTime ≤ l → l < (h.levels.history n).length → ∀ c z,
        z ∈ closedBall (0 : ℂ) (1 / 2) → 2 * β ≤ ‖radialCriticalPrefix data C n l c z‖) :
    ∀ᵐ θ : ℝ ∂volume, ∃ ε : ℝ, 0 < ε ∧ ε ≤ β ∧
      ∀ c P, IsRadialProfile data C c P → ∀ t ∈ Ico (0 : ℝ) 1, ε ≤ ‖P (radialPoint t θ)‖ := by
  classical
  obtain ⟨_, σ, hσ, hσgap⟩ := id hgap
  let (c : HistoryCriticalPoint f) : Countable (radialProfiles data C c) :=
    radialProfiles_countable data C hh hC hgap c
  let := finite_history_labels h
  let E (M : ℕ) := radialProfileEnergy data C (M + 1 : ℝ) β
  -- The real-valued weight agrees with the square root of the energy wherever
  -- the latter is finite. Almost every radius has finite energy a.e.
  let H (M : ℕ) (z : ℂ) := Real.sqrt ((E M z).toReal)
  have hU := data.parametrization_univalent
  have hp (p : ProfileIndex data C) := (profileRepresentative_spec p).1
  have hpU (p : ProfileIndex data C) := radial_profile_univalent data hh hC (hp p)
  have hpn (p : ProfileIndex data C) (z : ℂ) (hz : z ∈ unitDisk) :
      profileRepresentative p z ≠ 0 := radial_profile_nonzero data hh hC (hp p) hz
  have hdisk : MeasurableSet (unitDisk : Set ℂ) := Metric.isOpen_ball.measurableSet
  have hEm (M : ℕ) : Measurable (E M) := by
    change Measurable (HiProfileAreaSpec.radialProfileEnergy data C (M + 1 : ℝ) β)
    unfold HiProfileAreaSpec.radialProfileEnergy
    apply Measurable.tsum
    intro p
    let P := profileRepresentative p
    let A := radialProfileGoodSet data.parametrization P (M + 1 : ℝ) β
    have hPm : ContinuousOn P unitDisk := fun z hz => ((hpU p).1.2 z hz).continuousAt.continuousWithinAt
    have hPd : DifferentiableOn ℂ P unitDisk := fun z hz => ((hpU p).1.2 z hz).differentiableWithinAt
    have hd := (hPd.deriv Metric.isOpen_ball).continuousOn
    let F := fun z => ENNReal.ofReal (‖deriv P z / P z‖ ^ 2 / radialLogDenominator β ‖P z‖)
    have hF : Measurable (unitDisk.indicator F) := by
      apply measurable_of_restrict_of_restrict_compl hdisk
      · have heq : unitDisk.domRestrict (unitDisk.indicator F) = unitDisk.domRestrict F :=
          funext fun z => indicator_of_mem z.property F
        rw [heq]
        exact (((hd.div hPm (hpn p)).norm.domRestrict.measurable.pow_const 2).div
          ((measurable_radialLogDenominator β).comp hPm.norm.domRestrict.measurable)).ennreal_ofReal
      · have heq : (unitDiskᶜ : Set ℂ).domRestrict (unitDisk.indicator F) = fun _ => 0 :=
          funext fun z => indicator_of_notMem z.property F
        rw [heq]
        exact measurable_const
    have hi := hF.indicator (goodSet_measurable hU (hpU p) (hpn p) (M := (M + 1 : ℝ)) (β := β))
    rwa [indicator_indicator, inter_eq_left.mpr (show A ⊆ unitDisk from fun _ hz => hz.1)] at hi
  have hEf (M : ℕ) : (∫⁻ z in unitDisk, E M z * radialBoundaryWeight z) < ⊤ := by
    obtain ⟨K, hK⟩ := radialProfileArea_bound data C hh hC (M + 1 : ℝ) σ (le_add_of_nonneg_left (Nat.cast_nonneg M)) hσ hσgap
    obtain ⟨hb, hf⟩ := hK β hβ
    exact hb.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hf)
  have hHm (M : ℕ) : Measurable (unitDisk.indicator (H M)) :=
    (Real.continuous_sqrt.measurable.comp (hEm M).ennreal_toReal).indicator hdisk
  have hHn (M : ℕ) (z : ℂ) : 0 ≤ H M z := Real.sqrt_nonneg _
  have hHf (M : ℕ) : weightedDiskEnergy (H M) < ⊤ := by
    refine lt_of_le_of_lt ?_ (hEf M)
    unfold weightedDiskEnergy HiRadialWeightSpec.weightedDiskEnergy
    apply lintegral_mono
    intro z
    change ENNReal.ofReal (H M z ^ 2 * √(1 - ‖z‖)) ≤ E M z * radialBoundaryWeight z
    rw [show H M z ^ 2 = (E M z).toReal from Real.sq_sqrt ENNReal.toReal_nonneg,
      ENNReal.ofReal_mul ENNReal.toReal_nonneg]
    exact mul_le_mul_left ENNReal.ofReal_toReal_le _
  have hHrad := radialWeightBound_countable H hHm (fun M z _ => hHn M z) hHf
  have hErad := ae_all_iff.2 (fun M => ae_radial_energy_finite (hEm M) (hEf M))
  filter_upwards [radial_parametrization_bounded hU, hHrad, hErad] with θ hbounded hrad hfinite
  obtain ⟨M, _, hM⟩ := hbounded
  let L := 1 + ∫ r in Ioo (1 / 2 : ℝ) 1, H M (radialPoint r θ)
  have hL : 0 ≤ L := by
    dsimp [L]
    linarith [integral_nonneg (f := fun r => H M (radialPoint r θ)) (fun r => hHn M (radialPoint r θ))
      (μ := volume.restrict (Ioo (1 / 2 : ℝ) 1))]
  let ε := β * Real.exp (1 - Real.exp L)
  have hε : ε ≤ β := mul_le_of_le_one_right hβ.le
    (Real.exp_le_one_iff.mpr (sub_nonpos.mpr (Real.one_le_exp_iff.mpr hL)))
  refine ⟨ε, mul_pos hβ (Real.exp_pos _), hε, ?_⟩
  intro c P hP t ht
  let p : ProfileIndex data C := ⟨c, ⟨fun z => P z, ⟨P, hP, rfl⟩⟩⟩
  let Q := profileRepresentative p
  have heq (z : ℂ) (hz : z ∈ unitDisk) : Q z = P z :=
    (congrFun (profileRepresentative_spec p).2 ⟨z, hz⟩).symm
  rw [← heq _ (radialPoint_mem_disk (θ := θ) ht.1 ht.2)]
  obtain ⟨_, l, hl, hlim⟩ := hp p
  have hQinner {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1 / 2) : 2 * β ≤ ‖Q (radialPoint r θ)‖ :=
    finite_limit_inner_bound hinner hl hlim (by simpa [Metric.mem_closedBall, norm_radialPoint, abs_of_nonneg hr] using hr')
  by_cases ht' : t < 1 / 2
  · linarith [hQinner ht.1 ht'.le]
  apply radial_log_bound (hpU p).1 (hpn p) hβ (by linarith [hQinner (by norm_num) le_rfl])
    (hH := (hrad M (1 / 2) ⟨le_rfl, by norm_num⟩).1) (fun r => hHn M _) _ ⟨le_of_not_gt ht', ht.2⟩
  filter_upwards [hfinite M, ae_restrict_mem (μ := volume) (s := Ioo (1 / 2 : ℝ) 1)
    measurableSet_Ioo] with r hr hri hsmall hlarge
  let z := radialPoint r θ
  have hz0 : 0 ≤ r := by linarith [hri.1]
  have hz := radialPoint_mem_disk (θ := θ) hz0 hri.2
  have hgood : z ∈ radialProfileGoodSet data.parametrization Q (M + 1 : ℝ) β :=
    ⟨hz, (hM r ⟨hz0, hri.2⟩).trans (by linarith), hsmall, hlarge⟩
  have hlog : 0 ≤ Real.log (β / ‖Q z‖) := by
    have hqpos := norm_pos_iff.mpr (hpn p z hz)
    exact Real.log_nonneg ((le_div_iff₀ hqpos).2 (by simpa using hsmall.le))
  have hden : 0 < 1 + Real.log (β / ‖Q z‖) := by linarith
  have hterm : ENNReal.ofReal ((‖deriv Q z / Q z‖ / (1 + Real.log (β / ‖Q z‖))) ^ 2) ≤ E M z := by
    let term := fun p : ProfileIndex data C =>
      (radialProfileGoodSet data.parametrization (profileRepresentative p) (M + 1 : ℝ) β).indicator
        (fun w => ENNReal.ofReal (‖deriv (profileRepresentative p) w / profileRepresentative p w‖ ^ 2 /
          radialLogDenominator β ‖profileRepresentative p w‖)) z
    have hterm := ENNReal.le_tsum (f := term) p
    dsimp only [term] at hterm
    rw [indicator_of_mem hgood] at hterm
    change ENNReal.ofReal (‖deriv Q z / Q z‖ ^ 2 / radialLogDenominator β ‖Q z‖) ≤ E M z at hterm
    have hdeneq : radialLogDenominator β ‖Q z‖ = (1 + Real.log (β / ‖Q z‖)) ^ 2 := by
      change (1 + max 0 (Real.log (β / ‖Q z‖))) ^ 2 = _
      rw [max_eq_right hlog]
    simpa only [hdeneq, div_pow] using hterm
  have hsq := ENNReal.toReal_mono hr.ne hterm
  rw [ENNReal.toReal_ofReal (sq_nonneg _), ← Real.sq_sqrt ENNReal.toReal_nonneg] at hsq
  exact (sq_le_sq₀ (div_nonneg (norm_nonneg _) hden.le) (Real.sqrt_nonneg _)).mp hsq

open private inverse_holomorphic from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.CompactConvergence

theorem radialClearance : radialClearance_type := by
  classical
  intro d f u h data C hh hC hgap
  let : (freeFilter u).NeBot := u.val.neBot
  let := finite_history_labels h
  obtain ⟨β, hβ, hβ', hinner'⟩ := radialCriticalPrefix_halfDisk data C hh hC
  have hinner := hinner'.mono fun _ hn l hl hl' c z hz => (hn l hl hl' c z hz).2
  filter_upwards [radial_profile_clearance data C hh hC hgap hβ hinner] with θ hθ
  obtain ⟨ε, hε, hεβ, hθ⟩ := hθ
  refine ⟨ε, hε, ?_⟩
  intro t ht Z hZ
  let mseq := fun n => radialPrefixMinimum h C n (Z n)
  have hmseq : ∀ n, mseq n ∈ Icc (0 : ℝ) 1 := by
    intro n
    unfold mseq radialPrefixMinimum
    have hnonneg : ∀ r ∈ insert (1 : ℝ) {r : ℝ | ∃ l c, h.startTime ≤ l ∧
        l < (h.levels.history n).length ∧ r = min 1 ‖HiLogderSpec.scaledCriticalPrefix f
          (h.sourceChart n) l (C c) (h.units n c).val (Z n)‖}, 0 ≤ r := by
      intro r hr
      rcases hr with rfl | ⟨l, c, _, _, rfl⟩
      · norm_num
      · exact le_min zero_le_one (norm_nonneg _)
    exact ⟨le_csInf (insert_nonempty _ _) hnonneg,
      csInf_le ⟨0, hnonneg⟩ (mem_insert _ _)⟩
  obtain ⟨m, hm, hconv⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).ultrafilter_le_nhds
    (u.val.map mseq) (show Filter.map mseq (freeFilter u) ≤ 𝓟 (Icc 0 1) from
      le_principal_iff.mpr (Filter.mem_map.mpr (Eventually.of_forall hmseq)))
  have hmconv : Tendsto mseq (freeFilter u) (𝓝 m) := hconv
  refine ⟨m, ?_, hmconv⟩
  by_contra! hlt
  let r := (m + ε) / 2
  have hrε : r < ε := by dsimp [r]; linarith
  have hr1 : r < 1 := by linarith
  -- If the limit of the minima were below clearance, a single fixed label
  -- would witness a smaller modulus on a set in the ultrafilter.
  have hlow : ∀ᶠ n in freeFilter u, ∃ c l, h.startTime ≤ l ∧ l < (h.levels.history n).length ∧
      ‖HiLogderSpec.scaledCriticalPrefix f (h.sourceChart n) l (C c) (h.units n c).val (Z n)‖ < r := by
    filter_upwards [hmconv.eventually_lt_const (show m < r by dsimp [r]; linarith)] with n hn
    by_contra! hall
    apply (not_le_of_gt hn)
    unfold mseq radialPrefixMinimum
    apply le_csInf (insert_nonempty _ _)
    intro x hx
    rcases hx with rfl | ⟨l, c, ha, hb, rfl⟩
    · exact hr1.le
    · exact le_min hr1.le (hall c l ha hb)
  obtain ⟨c, hc⟩ := Ultrafilter.eventually_exists_iff.mp hlow
  let l := fun n => if hn : ∃ j, h.startTime ≤ j ∧ j < (h.levels.history n).length ∧
      ‖HiLogderSpec.scaledCriticalPrefix f (h.sourceChart n) j (C c) (h.units n c).val (Z n)‖ < r
    then Classical.choose hn else 0
  have hl : ∀ᶠ n in freeFilter u, h.startTime ≤ l n ∧ l n < (h.levels.history n).length ∧
      ‖HiLogderSpec.scaledCriticalPrefix f (h.sourceChart n) (l n) (C c) (h.units n c).val (Z n)‖ < r :=
    hc.mono (fun n hn => by simpa only [l, dite_eq_left hn] using Classical.choose_spec hn)
  have hltime : IsRadialPastTime h l := hl.mono fun _ hn => ⟨hn.1, hn.2.1⟩
  let a := radialPoint t θ
  have ha : a ∈ unitDisk := radialPoint_mem_disk (θ := θ) ht.1 ht.2
  let I := chartInverse unitDisk data.parametrization
  have hi : HolomorphicOn data.domain I := data.parametrization_image ▸
    (inverse_holomorphic (M := .plane) (N := .plane)
      data.parametrization_univalent.1 data.parametrization_univalent.2)
  have hau : data.parametrization a ∈ data.domain :=
    data.parametrization_image ▸ mem_image_of_mem data.parametrization ha
  have hia : I (data.parametrization a) = a :=
    data.parametrization_univalent.2.leftInvOn_invFunOn ha
  have hZa : Tendsto (fun n => I (Z n)) (freeFilter u) (𝓝 a) := by
    rw [← hia]
    exact (hi.2 _ hau).continuousAt.tendsto.comp hZ
  have hZd := hZ.eventually (hi.1.mem_nhds hau)
  obtain ⟨δ, hδ, hδsub⟩ := Metric.isOpen_iff.mp (show IsOpen unitDisk from isOpen_ball) a ha
  let K := closedBall a (δ / 2)
  have hK : IsCompact K := isCompact_closedBall _ _
  have hKu : K ⊆ unitDisk := (closedBall_subset_ball (by linarith)).trans hδsub
  have haK : a ∈ K := mem_closedBall_self (by positivity)
  have hZaK := hZa.eventually (closedBall_mem_nhds a (by positivity : 0 < δ / 2))
  have hbnd : ∀ᶠ n in freeFilter u, ‖radialCriticalPrefix data C n (l n) c (I (Z n))‖ < r := by
    filter_upwards [hl, hZd] with n hn hz
    change ‖HiLogderSpec.scaledCriticalPrefix f (h.sourceChart n) (l n) (C c)
      (h.units n c).val (data.parametrization (I (Z n)))‖ < r
    have hright : data.parametrization (I (Z n)) = Z n := by
      obtain ⟨x, hx, heq⟩ : Z n ∈ data.parametrization '' unitDisk := data.parametrization_image.symm ▸ hz
      rw [← heq]
      exact Function.invFunOn_apply_eq hx
    rw [hright]
    exact hn.2.2
  rcases radialCriticalPrefix_limit data C hh hC c l hltime with hinf | ⟨P, hP, hPh, _, hp⟩
  · have hc := hinf.2 K hK hKu (Real.arcsin (1 / Real.sqrt 2))
      (Real.arcsin_pos.mpr (by positivity))
    obtain ⟨n, hn, hnk, hnb⟩ := (hc.and (hZaK.and hbnd)).exists
    have hdist := hn _ hnk
    let w := radialCriticalPrefix data C n (l n) c (I (Z n))
    change sphericalDist (sphereFinite w) sphereInfty < _ at hdist
    have hw : ‖w‖ ≤ 1 := hnb.le.trans hr1.le
    have hs : Real.sqrt (1 + ‖w‖ ^ 2) ≤ Real.sqrt 2 :=
      Real.sqrt_le_sqrt (by nlinarith [norm_nonneg w])
    have hge : Real.arcsin (1 / Real.sqrt 2) ≤ sphericalDist (sphereFinite w) sphereInfty := by
      unfold sphericalDist DiskSpec.sphericalDist
      rw [D12Complex.Chordal.chordal_infty.2 w |>.1]
      exact Real.arcsin_le_arcsin (div_le_div_of_nonneg_left zero_le_one (by positivity) hs)
    exact hdist.not_ge hge
  · have hpconv := moving_plane_limit hP hK hKu hZa hZaK (hPh.2 a ha).continuousAt
    have hb : ‖P a‖ ≤ r := le_of_tendsto hpconv.norm (hbnd.mono fun _ hn => hn.le)
    have hcle : ε ≤ ‖P a‖ := by
      by_cases hnc : ∃ z ∈ unitDisk, ∃ w ∈ unitDisk, P z ≠ P w
      · exact hθ c P ⟨hnc, l, hltime, hP⟩ t ht
      · push Not at hnc
        have h0 : (0 : ℂ) ∈ closedBall (0 : ℂ) (1 / 2) := by simp
        have hin := finite_limit_inner_bound hinner hltime hP h0
        rw [hnc a ha 0 (show (0 : ℂ) ∈ Metric.ball 0 1 by simp)]
        linarith
    exact hrε.not_ge (hcle.trans hb)

end YeChenII
