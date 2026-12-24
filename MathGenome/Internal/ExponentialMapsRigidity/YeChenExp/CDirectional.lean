import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CDirectional
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CDirichlet
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CTruncBorel
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Calculus.Deriv.Slope

noncomputable section

open Set Filter Metric MeasureTheory D12Complex
open scoped ENNReal Topology

namespace YeChenExp

open Specs.YeChenExp.CDirectional

open private chain_riemann disk_open from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CChainLipschitz
open private chainComponent_eq disk_nhds_neBot disk_eventual_bounds
  diskGreen_formula fractionalLoss_eq from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CTruncBorel

local notation "S" => Specs.YeChenExp.CTruncDef.chainFractionalGreenLoss
local notation "A" => Specs.YeChenExp.CTruncDef.chainDirectionalLoss

private theorem directionalLog_linear {α : ℝ} (hα : α ∈ Icc (0 : ℝ) (1 / 2)) :
    Real.pi * Real.log (1 / (1 - α)) ≤ (2 * Real.pi * Real.log 2) * α := by
  have hc : ConcaveOn ℝ (Ioi (0 : ℝ)) Real.log := strictConcaveOn_log_Ioi.concaveOn
  have ha : 0 ≤ 1 - 2 * α := by linarith [hα.2]
  have hb : 0 ≤ 2 * α := by linarith [hα.1]
  have h := hc.2 (show (1 : ℝ) ∈ Ioi 0 from mem_Ioi.mpr zero_lt_one)
    (show (1 / 2 : ℝ) ∈ Ioi 0 from by norm_num) ha hb (by ring)
  have hm : (1 - 2 * α) • (1 : ℝ) + (2 * α) • (1 / 2 : ℝ) = 1 - α := by
    simp only [smul_eq_mul]
    ring
  rw [hm, Real.log_one, smul_zero, zero_add, smul_eq_mul, one_div, Real.log_inv] at h
  rw [one_div, Real.log_inv]
  nlinarith [mul_le_mul_of_nonneg_left h Real.pi_pos.le]

theorem directionalLog_linear_sharp : directionalLog_linear_sharp_type := by
  refine ⟨fun _ hα => directionalLog_linear hα, ?_⟩
  intro C hC
  have h := hC (1 / 2) (by constructor <;> norm_num)
  have he : (1 : ℝ) / (1 - 1 / 2) = 2 := by norm_num
  rw [he] at h
  linarith

private theorem tendsto_disk_log_ratio :
    Tendsto (fun t : ℝ => (1 - t ^ 2) / (-Real.log t)) (𝓝[≠] 1) (𝓝 2) := by
  have h := (Real.hasDerivAt_log one_ne_zero).tendsto_slope
  have ht : Tendsto (fun t : ℝ => 1 + t) (𝓝[≠] 1) (𝓝 (1 + 1)) :=
    (continuousAt_const.add continuousAt_id).tendsto.mono_left nhdsWithin_le_nhds
  rw [inv_one] at h
  have hr := ht.div h one_ne_zero
  norm_num at hr
  apply hr.congr'
  apply Eventually.of_forall
  intro t
  change (1 + t) / slope Real.log 1 t = _
  simp only [slope_fun_def_field, Real.log_one, sub_zero, div_div_eq_mul_div]
  rw [show (1 + t) * (t - 1) = -(1 - t ^ 2) by ring, neg_div, div_neg]

private theorem boundary_disk_ratio {z w : ℕ → ℂ} {α : ℝ}
    (hz : Tendsto (fun n => ‖z n‖) atTop (𝓝 1))
    (hzw : ∀ᶠ n in atTop, z n ≠ 0 ∧ ‖z n‖ < 1 ∧ w n ≠ 0 ∧ ‖w n‖ < 1)
    (hα : α < 1)
    (hloss : Tendsto (fun n => 1 - (-Real.log ‖w n‖) / (-Real.log ‖z n‖))
      atTop (𝓝 α)) :
    Tendsto (fun n => (1 - ‖z n‖ ^ 2) / (1 - ‖w n‖ ^ 2)) atTop
      (𝓝 (1 / (1 - α))) := by
  have hzlog : Tendsto (fun n => -Real.log ‖z n‖) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, Real.log_one, neg_zero] using
      ((Real.continuousAt_log one_ne_zero).tendsto.comp hz).neg
  have hq : Tendsto (fun n => (-Real.log ‖w n‖) / (-Real.log ‖z n‖))
      atTop (𝓝 (1 - α)) := by
    simpa only [sub_sub_cancel] using (tendsto_const_nhds (x := (1 : ℝ))).sub hloss
  have hwlog : Tendsto (fun n => -Real.log ‖w n‖) atTop (𝓝 0) := by
    rw [← mul_zero (1 - α)]
    apply (hq.mul hzlog).congr'
    filter_upwards [hzw] with n hn
    exact div_mul_cancel₀ _ (neg_ne_zero.mpr (Real.log_neg (norm_pos_iff.mpr hn.1) hn.2.1).ne)
  have hw : Tendsto (fun n => ‖w n‖) atTop (𝓝 1) := by
    have he := Real.continuous_exp.continuousAt.tendsto.comp hwlog.neg
    simp only [neg_zero, Real.exp_zero, neg_neg] at he
    exact he.congr' (hzw.mono fun n hn => Real.exp_log (norm_pos_iff.mpr hn.2.2.1))
  have hzn : Tendsto (fun n => ‖z n‖) atTop (𝓝[≠] 1) :=
    tendsto_nhdsWithin_iff.mpr ⟨hz, hzw.mono fun n hn => hn.2.1.ne⟩
  have hwn : Tendsto (fun n => ‖w n‖) atTop (𝓝[≠] 1) :=
    tendsto_nhdsWithin_iff.mpr ⟨hw, hzw.mono fun n hn => hn.2.2.2.ne⟩
  have ht := (tendsto_disk_log_ratio.comp hzn).div
    ((tendsto_disk_log_ratio.comp hwn).mul hq) (by positivity)
  rw [show (2 : ℝ) / (2 * (1 - α)) = 1 / (1 - α) by
    field_simp [sub_ne_zero.mpr hα.ne']] at ht
  apply ht.congr'
  filter_upwards [hzw] with n hn
  have hzlog_ne := (Real.log_neg (norm_pos_iff.mpr hn.1) hn.2.1).ne
  have hwlog_ne := (Real.log_neg (norm_pos_iff.mpr hn.2.2.1) hn.2.2.2).ne
  have hwsq : 1 - ‖w n‖ ^ 2 ≠ 0 := by
    have h := norm_nonneg (w n)
    nlinarith [hn.2.2.2, mul_pos (sub_pos.mpr hn.2.2.2) (show 0 < 1 + ‖w n‖ by positivity)]
  simp only [Pi.div_apply, Function.comp_apply]
  field_simp [hzlog_ne, hwlog_ne, hwsq]

/-- The weights for the exterior poles converge pointwise in the open disk. -/
private theorem directionalWeight_tendsto {z : ℕ → ℂ} {ξ u : ℂ}
    (hz : Tendsto z atTop (𝓝 ξ)) (hξ : ‖ξ‖ = 1) (hu : ‖u‖ < 1) :
    Tendsto (fun n => ‖z n‖ ^ 2 / ‖1 - star (z n) * u‖ ^ 2) atTop
      (𝓝 ((‖u - ξ‖ ^ 2)⁻¹)) := by
  have hstar : star ξ * ξ = 1 := by
    rw [mul_comm]
    change ξ * (starRingEnd ℂ) ξ = 1
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hξ]
    norm_num
  have hn : ‖1 - star ξ * u‖ = ‖u - ξ‖ := by
    rw [show 1 - star ξ * u = -(star ξ * (u - ξ)) by rw [mul_sub, hstar]; ring,
      norm_neg, norm_mul, norm_star, hξ, one_mul]
  have hne : ‖1 - star ξ * u‖ ^ 2 ≠ 0 := by
    rw [hn]
    exact pow_ne_zero _ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr
      (fun e => by rw [e, hξ] at hu; exact (lt_irrefl _ hu))))
  have hd : Tendsto (fun n => ‖1 - star (z n) * u‖) atTop (𝓝 ‖1 - star ξ * u‖) :=
    ((tendsto_const_nhds.sub ((Complex.continuous_conj.continuousAt.tendsto.comp hz).mul
      tendsto_const_nhds))).norm
  have hdiv := (hz.norm.pow 2).div (hd.pow 2) hne
  change Tendsto (fun n => ‖z n‖ ^ 2 / ‖1 - star (z n) * u‖ ^ 2) atTop
    (𝓝 (‖ξ‖ ^ 2 / ‖1 - star ξ * u‖ ^ 2)) at hdiv
  simpa only [hn, hξ, one_pow, one_div] using hdiv

private theorem directionalWeight_fatou {D : Set ℂ} (hD : IsOpen D)
    {z : ℕ → ℂ} {ξ : ℂ} {B : ℕ → ℝ} {b : ℝ}
    (hz : Tendsto z atTop (𝓝 ξ)) (hξ : ‖ξ‖ = 1)
    (hb : Tendsto B atTop (𝓝 b))
    (hbound : ∀ᶠ n in atTop, z n ∈ unitDisk ∧
      (∫ u in unitDisk \ D, ‖z n‖ ^ 2 / ‖1 - star (z n) * u‖ ^ 2 ∂planeArea) ≤ B n) :
    IntegrableOn (fun u : ℂ => (‖u - ξ‖ ^ 2)⁻¹) (unitDisk \ D) planeArea ∧
      (∫ u in unitDisk \ D, (‖u - ξ‖ ^ 2)⁻¹ ∂planeArea) ≤ b := by
  let E := unitDisk \ D
  let μ := planeArea.restrict E
  let W : ℕ → ℂ → ℝ := fun n u => ‖z n‖ ^ 2 / ‖1 - star (z n) * u‖ ^ 2
  let V : ℂ → ℝ := fun u => (‖u - ξ‖ ^ 2)⁻¹
  let F : ℕ → ℂ → ℝ≥0∞ := fun n u => ENNReal.ofReal (W n u)
  have hEm : MeasurableSet E := disk_open.measurableSet.diff hD.measurableSet
  have hW : ∀ n, Measurable (W n) := by
    intro n
    dsimp only [W]
    fun_prop
  have hV : Measurable V := by
    dsimp only [V]
    fun_prop
  have hVnn : 0 ≤ᵐ[μ] V := ae_of_all _ (fun u => by dsimp [V]; positivity)
  have hlim : ∀ᵐ u ∂μ, liminf (fun n => F n u) atTop = ENNReal.ofReal (V u) := by
    apply (ae_restrict_mem hEm).mono
    intro u hu
    apply Tendsto.liminf_eq
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (directionalWeight_tendsto hz hξ (mem_ball_zero_iff.mp hu.1))
  have hle : (∫⁻ u, ENNReal.ofReal (V u) ∂μ) ≤ ENNReal.ofReal b := by
    calc
      _ = ∫⁻ u, liminf (fun n => F n u) atTop ∂μ := lintegral_congr_ae (hlim.mono fun _ h => h.symm)
      _ ≤ liminf (fun n => ∫⁻ u, F n u ∂μ) atTop :=
        lintegral_liminf_le (fun n => (hW n).ennreal_ofReal)
      _ ≤ liminf (fun n => ENNReal.ofReal (B n)) atTop := by
        refine liminf_le_liminf ?_ ⟨0, Eventually.of_forall (fun _ => zero_le)⟩
          (isCoboundedUnder_ge_of_eventually_le _ (Eventually.of_forall (fun _ => le_top)))
        filter_upwards [hbound] with n hn
        have hi : Integrable (W n) μ :=
          (dirichletKernel_weight_integrable hn.1).mono_set sdiff_subset
        rw [show (∫⁻ u, F n u ∂μ) = ENNReal.ofReal (∫ u, W n u ∂μ) from
          (ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ (fun u => by dsimp [W]; positivity))).symm]
        exact ENNReal.ofReal_le_ofReal hn.2
      _ = _ := (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hb).liminf_eq
  refine ⟨⟨hV.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hVnn).mpr
    (hle.trans_lt ENNReal.ofReal_lt_top)⟩, ?_⟩
  change (∫ u, V u ∂μ) ≤ b
  rw [integral_eq_lintegral_of_nonneg_ae hVnn hV.aestronglyMeasurable]
  have hbnonneg : 0 ≤ b := by
    apply ge_of_tendsto hb
    exact hbound.mono fun n hn => (integral_nonneg (f := W n)
      (fun u => by dsimp [W]; positivity)).trans hn.2
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq (ENNReal.toReal_ofReal hbnonneg)

theorem chainDirectionalArea_bound : chainDirectionalArea_bound_type := by
  intro n Ω U hΩ hU r hr K hK ξ α hα
  obtain ⟨_, hD, hsub⟩ := chainTruncation_domains hΩ hU r hr K hK
  obtain ⟨_, hb, hoff⟩ := chainFractionalGreenLoss_continuous hΩ hU r hr K hK
  have hα0 := ((chainDirectionalLoss_lowerSemicontinuous hΩ hU r hr K hK).1 ξ).1
  have hα1 : α < 1 := by linarith
  have hξ : ‖(ξ : ℂ)‖ = 1 := by
    exact mem_sphere_zero_iff_norm.mp ξ.prop
  let D := chainTruncatedDisk U r K
  have hcomponent : connectedComponentIn D 0 = D := chainComponent_eq hD
  obtain ⟨_, hpComponent, hI0, _⟩ := normalized_riemann_pair (chain_riemann hD)
  let I := (normalizedRiemannPair D 0).1
  let J := (normalizedRiemannPair D 0).2
  change I 0 = 0 at hI0
  have hp : BiholomorphicPair unitDisk D I J := by
    rw [← hcomponent]
    exact hpComponent
  have : NeBot (𝓝[unitDisk] (ξ : ℂ)) := disk_nhds_neBot (sphere_subset_closedBall ξ.prop)
  have hbounds := disk_eventual_bounds hb (ξ : ℂ)
  obtain ⟨z, hzl, hz⟩ := exists_seq_tendsto_liminf
    (isCoboundedUnder_ge_of_eventually_le _ hbounds.2) (show IsBoundedUnder (· ≥ ·)
      (𝓝[unitDisk] (ξ : ℂ)) (S U r K) from ⟨0, hbounds.1⟩)
  change Tendsto (fun n => S U r K (z n)) atTop (𝓝 α) at hzl
  have hz₀ := (tendsto_nhdsWithin_iff.mp hz).1
  have hzin : ∀ᶠ n in atTop, z n ∈ D ∧ z n ≠ 0 := by
    have hn : (ξ : ℂ) ≠ 0 := by
      intro e
      rw [e, norm_zero] at hξ
      norm_num at hξ
    have hne := hz₀.eventually (isClosed_singleton.isOpen_compl.mem_nhds hn)
    filter_upwards [(tendsto_nhdsWithin_iff.mp hz).2, hzl.eventually_lt_const hα1, hne]
      with n hzDisk hnloss hnzero
    refine ⟨?_, hnzero⟩
    by_contra hnD
    exact hnloss.ne (hoff (z n) ⟨hzDisk, hnD⟩)
  let w : ℕ → ℂ := fun n => J (z n)
  have hwin : ∀ᶠ n in atTop, w n ∈ unitDisk ∧ I (w n) = z n ∧ z n ≠ 0 :=
    hzin.mono fun n hn => ⟨hp.2.2.2.1 hn.1, hp.2.2.2.2.2 hn.1, hn.2⟩
  have hzw : ∀ᶠ n in atTop, z n ≠ 0 ∧ ‖z n‖ < 1 ∧ w n ≠ 0 ∧ ‖w n‖ < 1 := by
    filter_upwards [hzin, hwin] with n hn hw
    refine ⟨hn.2, mem_ball_zero_iff.mp (hsub hn.1), ?_, mem_ball_zero_iff.mp hw.1⟩
    exact fun he => hn.2 (by rw [← hw.2.1, he, hI0])
  have hloss : Tendsto (fun n => 1 - (-Real.log ‖w n‖) / (-Real.log ‖z n‖))
      atTop (𝓝 α) := by
    apply hzl.congr'
    filter_upwards [hzin] with n hn
    have hgreen := planeGreen_eq_riemann (chain_riemann hD)
      hpComponent hI0 (hcomponent.symm ▸ hn.1) hn.2
    rw [fractionalLoss_eq hn.2, diskGreen_formula (hsub hn.1), hgreen]
  have hratio := boundary_disk_ratio (hξ ▸ hz₀.norm) hzw hα1 hloss
  let B : ℕ → ℝ := fun n => Real.pi * Real.log ((1 - ‖z n‖ ^ 2) / (1 - ‖w n‖ ^ 2))
  have hB : Tendsto B atTop (𝓝 (Real.pi * Real.log (1 / (1 - α)))) :=
    tendsto_const_nhds.mul ((Real.continuousAt_log (by positivity : 1 / (1 - α) ≠ 0)).tendsto.comp hratio)
  have hbound : ∀ᶠ n in atTop, z n ∈ unitDisk ∧
      (∫ u in unitDisk \ D, ‖z n‖ ^ 2 / ‖1 - star (z n) * u‖ ^ 2 ∂planeArea) ≤ B n := by
    filter_upwards [hwin, hzin] with n hw hn
    refine ⟨hsub hn.1, ?_⟩
    have h := dirichletEnergy_removed D I J (w n) hsub hp hI0 hw.1
      (hw.2.1.symm ▸ hn.2)
    dsimp only at h
    rw [hw.2.1] at h
    have h₁ := mul_le_mul_of_nonneg_left
      (h.le.trans (sub_le_self _ ENNReal.toReal_nonneg)) Real.pi_pos.le
    rw [← mul_assoc, mul_inv_cancel₀ Real.pi_ne_zero, one_mul] at h₁
    exact h₁
  obtain ⟨hi, he⟩ := directionalWeight_fatou hD.1 hz₀ hξ hB hbound
  exact ⟨hi, he, directionalLog_linear ⟨hα0, hα⟩⟩

end YeChenExp
