import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MCutoffEnergy
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Area
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MLogDeriv
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Batteries.Tactic.OpenPrivate

noncomputable section

open Set MeasureTheory MeasureTheory.Measure Filter
open scoped ENNReal NNReal Topology

namespace YeChenExp

abbrev logCutoff := Specs.YeChenExp.MCutoffEnergy.logCutoff
abbrev logCutoffEnergyDensity := Specs.YeChenExp.MCutoffEnergy.logCutoffEnergyDensity
abbrev cutoffStripWidth := Specs.YeChenExp.MCutoffEnergy.cutoffStripWidth

open private real_deriv_log_norm from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Koebe
open private density_disk path_extend_mem one_piece_path holomorphic_contDiffOn_real from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Hyperbolic

private theorem cutoff_clamp {a κ : ℝ} (h : a < κ) (z : ℂ) :
    logCutoff a κ z =
      min 1 (max 0 ((-Real.log (max (Real.exp (-κ)) ‖z‖) - a) / (κ - a))) := by
  have hd : 0 < κ - a := sub_pos.mpr h
  unfold logCutoff Specs.YeChenExp.MCutoffEnergy.logCutoff
  split_ifs with hlo hhi
  · rw [max_eq_left hlo, Real.log_exp, neg_neg, div_self hd.ne']
    norm_num
  · rw [max_eq_right (le_of_not_ge hlo)]
    have hlog : -a ≤ Real.log ‖z‖ := by
      rw [← Real.log_exp (-a)]
      exact Real.log_le_log (Real.exp_pos _) hhi
    have hz : (-Real.log ‖z‖ - a) / (κ - a) ≤ 0 := by
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) hd.le
    rw [max_eq_left hz]
    norm_num
  · rw [max_eq_right (le_of_not_ge hlo)]
    have hr : 0 < ‖z‖ := (Real.exp_pos _).trans (lt_of_not_ge hlo)
    have h₁ := Real.log_lt_log (Real.exp_pos _) (lt_of_not_ge hlo)
    have h₂ := Real.log_lt_log hr (lt_of_not_ge hhi)
    rw [Real.log_exp] at h₁ h₂
    rw [max_eq_right (div_nonneg (by linarith) hd.le),
      min_eq_right ((div_le_iff₀ hd).2 (by linarith))]

private theorem cutoff_range {a κ : ℝ} (h : a < κ) (z : ℂ) :
    logCutoff a κ z ∈ Icc (0 : ℝ) 1 := by
  rw [cutoff_clamp h]
  exact ⟨le_min zero_le_one (le_max_left ..), min_le_left ..⟩

private theorem cutoff_lipschitz {a κ : ℝ} (h : a < κ) :
    ∃ K : ℝ≥0, LipschitzWith K (logCutoff a κ) := by
  let r := Real.exp (-κ)
  let d := κ - a
  have hr : 0 < r := Real.exp_pos _
  have hd : 0 < d := sub_pos.mpr h
  let K : ℝ≥0 := ⟨(d * r)⁻¹, by positivity⟩
  have hlog : LipschitzOnWith K (fun t : ℝ => (-Real.log t - a) / d) (Ici r) := by
    apply (convex_Ici r).lipschitzOnWith_of_nnnorm_hasFDerivWithin_le
      (f' := fun t => ContinuousLinearMap.toSpanSingleton ℝ (-(t⁻¹) / d))
    · intro t ht
      have hp := hr.trans_le ht
      exact ((((Real.hasDerivAt_log hp.ne').neg.sub_const a).div_const d).hasFDerivAt).hasFDerivWithinAt
    · intro t ht
      have hp := hr.trans_le ht
      change ‖ContinuousLinearMap.toSpanSingleton ℝ (-(t⁻¹) / d)‖₊ ≤ K
      rw [← NNReal.coe_le_coe]
      change ‖ContinuousLinearMap.toSpanSingleton ℝ (-(t⁻¹) / d)‖ ≤ (d * r)⁻¹
      simp only [ContinuousLinearMap.norm_toSpanSingleton, norm_div, norm_neg,
        Real.norm_eq_abs, abs_of_pos hd, abs_of_pos (inv_pos.mpr hp)]
      rw [mul_inv, mul_comm]
      exact div_le_div_of_nonneg_right (inv_le_inv₀ hp hr |>.2 ht) hd.le
  have hf : LipschitzWith 1 (fun z : ℂ => max r ‖z‖) := lipschitzWith_one_norm.const_max r
  have hc := lipschitzOnWith_univ.mp (hlog.comp hf.lipschitzOnWith (s := univ) (fun z _ => le_max_left r ‖z‖))
  refine ⟨K * 1, ?_⟩
  convert (hc.const_max 0).const_min 1 using 1
  ext z
  exact cutoff_clamp h z

private theorem cutoff_eq_transition {a κ : ℝ} {z : ℂ}
    (h₁ : Real.exp (-κ) < ‖z‖) (h₂ : ‖z‖ < Real.exp (-a)) :
    logCutoff a κ =ᶠ[𝓝 z] fun w => (-Real.log ‖w‖ - a) / (κ - a) := by
  filter_upwards [ContinuousAt.eventually_lt (f := fun _ : ℂ => Real.exp (-κ))
    continuousAt_const continuous_norm.continuousAt h₁, ContinuousAt.eventually_lt
    (g := fun _ : ℂ => Real.exp (-a)) continuous_norm.continuousAt continuousAt_const h₂] with w hw₁ hw₂
  simp [logCutoff, Specs.YeChenExp.MCutoffEnergy.logCutoff, not_le.mpr hw₁, not_le.mpr hw₂]

private theorem cutoffEnergyDensity_measurable (a κ : ℝ) :
    Measurable (logCutoffEnergyDensity a κ) := by
  unfold logCutoffEnergyDensity Specs.YeChenExp.MCutoffEnergy.logCutoffEnergyDensity
  apply Measurable.ite
  · exact (measurableSet_lt measurable_const continuous_norm.measurable).inter
      (measurableSet_lt continuous_norm.measurable measurable_const)
  · fun_prop
  · exact measurable_const

private theorem logCutoff_gradient_transition {a κ : ℝ} (h : a < κ) {z : ℂ}
    (h₁ : Real.exp (-κ) < ‖z‖) (h₂ : ‖z‖ < Real.exp (-a)) :
    DifferentiableAt ℝ (logCutoff a κ) z ∧
      ‖fderiv ℝ (logCutoff a κ) z‖ = ((κ - a) * ‖z‖)⁻¹ := by
  have hp := (Real.exp_pos (-κ)).trans h₁
  have hd := sub_pos.mpr h
  have hn : z ≠ 0 := norm_pos_iff.mp hp
  have hN := (Real.hasDerivAt_sqrt (pow_ne_zero 2 hp.ne')).comp_hasFDerivAt z
    ((hasStrictFDerivAt_norm_sq z).hasFDerivAt)
  have hN' : HasFDerivAt (fun w : ℂ => ‖w‖)
      ((2 * ‖z‖)⁻¹ • (2 • innerSL ℝ z)) z := by
    convert hN using 1
    · ext w
      exact (Real.sqrt_sq (norm_nonneg w)).symm
    · rw [Real.sqrt_sq (norm_nonneg z), one_div]
  have hf := (((Real.hasDerivAt_log hp.ne').comp_hasFDerivAt z hN').neg.sub_const a).const_smul ((κ - a)⁻¹)
  have hf' := hf.congr_of_eventuallyEq (show logCutoff a κ =ᶠ[𝓝 z]
      ((κ - a)⁻¹ • (fun w : ℂ => (-Real.log ‖w‖ - a))) from
      (cutoff_eq_transition h₁ h₂).mono (fun w hw => by simpa [div_eq_inv_mul] using hw))
  refine ⟨hf'.differentiableAt, ?_⟩
  rw [hf'.fderiv]
  simp only [norm_smul, Real.norm_eq_abs, abs_of_pos hp, abs_of_pos hd, norm_neg, norm_inv,
    abs_of_pos (show 0 < 2 * ‖z‖ by positivity)]
  rw [show (2 : ℕ) • innerSL ℝ z = (2 : ℝ) • innerSL ℝ z by simp only [two_smul],
    norm_smul, innerSL_apply_norm]
  norm_num [Real.norm_eq_abs]
  field_simp

theorem logCutoff_gradient : Specs.YeChenExp.MCutoffEnergy.logCutoff_gradient_type := by
  intro a κ h
  have hae (r : ℝ) : ∀ᵐ z : ℂ ∂planeArea, ‖z‖ ≠ r := by
    rw [ae_iff]
    simpa only [planeArea, Specs.YeChenExp.Base.planeArea, not_not, ← mem_sphere_zero_iff_norm, ofPred_mem_eq] using
      addHaar_sphere (volume : Measure ℂ) 0 r
  filter_upwards [hae (Real.exp (-κ)), hae (Real.exp (-a))] with z h₁ h₂
  by_cases hlo : ‖z‖ < Real.exp (-κ)
  · have he : logCutoff a κ =ᶠ[𝓝 z] fun _ => (1 : ℝ) := by
      filter_upwards [ContinuousAt.eventually_lt (g := fun _ : ℂ => Real.exp (-κ)) continuous_norm.continuousAt continuousAt_const hlo]
        with w hw
      exact ite_eq_left (le_of_lt hw)
    have hf := (hasFDerivAt_const (𝕜 := ℝ) (c := (1 : ℝ)) (x := z)).congr_of_eventuallyEq he
    exact ⟨hf.differentiableAt, by simp [hf.fderiv, Specs.YeChenExp.MCutoffEnergy.logCutoffEnergyDensity, hlo.not_gt]⟩
  · have hr : Real.exp (-κ) < ‖z‖ := lt_of_le_of_ne (le_of_not_gt hlo) h₁.symm
    by_cases hhi : Real.exp (-a) < ‖z‖
    · have he : logCutoff a κ =ᶠ[𝓝 z] fun _ => (0 : ℝ) := by
        filter_upwards [ContinuousAt.eventually_lt (f := fun _ : ℂ => Real.exp (-κ)) continuousAt_const continuous_norm.continuousAt hr,
          ContinuousAt.eventually_lt (f := fun _ : ℂ => Real.exp (-a)) continuousAt_const continuous_norm.continuousAt hhi] with w hw hw'
        simp [logCutoff, Specs.YeChenExp.MCutoffEnergy.logCutoff, not_le.mpr hw, le_of_lt hw']
      have hf := (hasFDerivAt_const (𝕜 := ℝ) (c := (0 : ℝ)) (x := z)).congr_of_eventuallyEq he
      exact ⟨hf.differentiableAt, by simp [hf.fderiv, Specs.YeChenExp.MCutoffEnergy.logCutoffEnergyDensity, hhi.not_gt]⟩
    · have hR := lt_of_le_of_ne (le_of_not_gt hhi) h₂
      obtain ⟨hf, hn⟩ := logCutoff_gradient_transition h hr hR
      exact ⟨hf, by simp [hn, Specs.YeChenExp.MCutoffEnergy.logCutoffEnergyDensity, hr, hR]⟩


theorem logCutoff_totalEnergy : Specs.YeChenExp.MCutoffEnergy.logCutoff_totalEnergy_type := by
  intro a κ h
  let r := Real.exp (-κ)
  let R := Real.exp (-a)
  let d := κ - a
  have hr : 0 < r := Real.exp_pos _
  have hR : 0 < R := Real.exp_pos _
  have hRR : r < R := Real.exp_lt_exp.mpr (by linarith)
  have hd : 0 < d := sub_pos.mpr h
  let F (t : ℝ) : ℝ≥0∞ := (Ioo r R).indicator (fun x => ENNReal.ofReal ((d ^ 2)⁻¹ * x⁻¹)) t
  have hF : Measurable F :=
    ((measurable_const.mul measurable_inv).ennreal_ofReal).indicator measurableSet_Ioo
  have hpolar (p : ℝ × ℝ) (hp : p ∈ Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi) :
      ENNReal.ofReal p.1 • logCutoffEnergyDensity a κ (Complex.polarCoord.symm p) = F p.1 := by
    have ht : 0 < p.1 := hp.1
    rw [smul_eq_mul]
    unfold logCutoffEnergyDensity Specs.YeChenExp.MCutoffEnergy.logCutoffEnergyDensity
    rw [Complex.norm_polarCoord_symm, abs_of_pos ht]
    change (ENNReal.ofReal p.1 * if r < p.1 ∧ p.1 < R then _ else 0) = _
    by_cases hm : p.1 ∈ Ioo r R
    · rw [ite_eq_left (show r < p.1 ∧ p.1 < R from hm), show F p.1 = _ from indicator_of_mem hm _, ← ENNReal.ofReal_mul ht.le]
      congr 1
      change p.1 * ((d * p.1)⁻¹ ^ 2) = (d ^ 2)⁻¹ * p.1⁻¹
      field_simp
    · rw [ite_eq_right (show ¬ (r < p.1 ∧ p.1 < R) from hm), mul_zero, show F p.1 = _ from indicator_of_notMem hm _]
  change (∫⁻ z, logCutoffEnergyDensity a κ z) = ENNReal.ofReal _
  rw [← Complex.lintegral_comp_polarCoord_symm, polarCoord_target]
  calc
    _ = ∫⁻ p in Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi, F p.1 := by
      exact setLIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) hpolar
    _ = (∫⁻ t in Ioo r R, ENNReal.ofReal ((d ^ 2)⁻¹ * t⁻¹)) *
        ENNReal.ofReal (2 * Real.pi) := by
      change (∫⁻ p : ℝ × ℝ in Ioi 0 ×ˢ Ioo (-Real.pi) Real.pi, F p.1
        ∂(volume : Measure ℝ).prod volume) = _
      rw [setLIntegral_prod (fun p : ℝ × ℝ => F p.1) (hF.comp measurable_fst).aemeasurable]
      simp only [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo]
      rw [lintegral_mul_const'' _ hF.aemeasurable]
      rw [show Real.pi - -Real.pi = 2 * Real.pi by ring]
      congr 1
      dsimp only [F]
      rw [lintegral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
        show Ioo r R ∩ Ioi 0 = Ioo r R from
          inter_eq_left.mpr (fun _ ht => hr.trans ht.1)]
    _ = _ := by
      have hInv : IntervalIntegrable (fun t : ℝ => t⁻¹) volume r R :=
        (continuousOn_inv₀.mono (fun t ht => ne_of_gt (hr.trans_le ((uIcc_of_le hRR.le ▸ ht).1)))).intervalIntegrable
      have hi := hInv.const_mul ((d ^ 2)⁻¹)
      rw [restrict_Ioo_eq_restrict_Ioc,
        ← ofReal_integral_eq_lintegral_ofReal (hi.1),
        ← intervalIntegral.integral_of_le hRR.le, intervalIntegral.integral_const_mul,
        integral_inv_of_pos hr hR, Real.log_div hR.ne' hr.ne']
      dsimp only [R, r]
      rw [Real.log_exp, Real.log_exp, ← ENNReal.ofReal_mul (by
        have he : -a - -κ = d := by dsimp [d]; ring
        rw [he]; positivity)]
      change ENNReal.ofReal (((d ^ 2)⁻¹ * (-a - -κ)) * (2 * Real.pi)) =
        ENNReal.ofReal (2 * Real.pi / d)
      congr 1
      rw [show -a - -κ = d by dsimp [d]; ring]
      field_simp
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      exact mul_nonneg (by positivity) (inv_nonneg.mpr (hr.trans ht.1).le)



/-- Where the cutoff is constant at an extremal value its derivative vanishes,
even if the curve touches or follows one of the cutoff circles. -/
private theorem cutoff_curve_deriv_le {a κ t : ℝ} (h : a < κ) {w : ℝ → ℂ} {v : ℂ}
    (hw : HasDerivAt w v t) :
    ‖deriv (logCutoff a κ ∘ w) t‖ ≤
      (if Real.exp (-κ) < ‖w t‖ ∧ ‖w t‖ < Real.exp (-a)
        then ((κ - a) * ‖w t‖)⁻¹ * ‖v‖ else 0) := by
  split_ifs with ht
  · have hn := (Real.exp_pos (-κ)).trans ht.1
    have hl := real_deriv_log_norm hw (norm_pos_iff.mp hn)
    have hf := (hl.neg.sub_const a).div_const (κ - a)
    have he := (cutoff_eq_transition ht.1 ht.2).comp_tendsto hw.continuousAt
    have hf' := hf.congr_of_eventuallyEq he
    rw [hf'.deriv, norm_div, norm_neg]
    simp only [Real.norm_eq_abs, abs_of_pos (sub_pos.mpr h)]
    calc
      _ ≤ ‖v / w t‖ / (κ - a) :=
        div_le_div_of_nonneg_right (Complex.abs_re_le_norm _) (sub_nonneg.mpr h.le)
      _ = _ := by
        rw [norm_div]
        field_simp
  · have hz : logCutoff a κ (w t) = 0 ∨ logCutoff a κ (w t) = 1 := by
      by_cases h₁ : ‖w t‖ ≤ Real.exp (-κ)
      · exact Or.inr (ite_eq_left h₁)
      · have h₂ : Real.exp (-a) ≤ ‖w t‖ :=
          le_of_not_gt (fun hl => ht ⟨lt_of_not_ge h₁, hl⟩)
        exact Or.inl (by simp [Specs.YeChenExp.MCutoffEnergy.logCutoff, h₁, h₂])
    have hD : deriv (logCutoff a κ ∘ w) t = 0 := by
      rcases hz with hz | hz
      · apply IsLocalMin.deriv_eq_zero
        exact Eventually.of_forall (fun s => by
          change logCutoff a κ (w t) ≤ logCutoff a κ (w s)
          rw [hz]
          exact (cutoff_range h _).1)
      · apply IsLocalMax.deriv_eq_zero
        exact Eventually.of_forall (fun s => by
          change logCutoff a κ (w s) ≤ logCutoff a κ (w t)
          rw [hz]
          exact (cutoff_range h _).2)
    simp [hD]

private theorem displacement_le_lintegral {F : ℝ → ℝ} {s t : ℝ} (hst : s ≤ t)
    (hF : AbsolutelyContinuousOnInterval F s t) :
    ENNReal.ofReal |F t - F s| ≤ ∫⁻ x in Ioc s t, ‖deriv F x‖ₑ := by
  rw [← hF.integral_deriv_eq_sub, intervalIntegral.integral_of_le hst, ← Real.norm_eq_abs,
    ← ofReal_integral_norm_eq_lintegral_enorm hF.intervalIntegrable_deriv.1]
  exact ENNReal.ofReal_le_ofReal (norm_integral_le_integral_norm _)

private theorem cutoff_absContinuous {a κ s t : ℝ} {γ : ℝ → ℂ} {g : ℂ → ℂ}
    (h : a < κ) (hst : s ≤ t) (hc : ContDiffOn ℝ 1 γ (Icc s t))
    (hg : UnivalentOn unitDisk g) (hm : MapsTo γ (Icc s t) unitDisk) :
    AbsolutelyContinuousOnInterval (logCutoff a κ ∘ g ∘ γ) s t := by
  obtain ⟨K, hK⟩ := cutoff_lipschitz h
  apply hK.comp_absolutelyContinuousOnInterval
  apply ContDiffOn.absolutelyContinuousOnInterval
  rw [uIcc_of_le hst]
  exact (holomorphic_contDiffOn_real hg.1).comp hc hm

private theorem cutoff_curve_speed {a κ t : ℝ} (h : a < κ) {γ : ℝ → ℂ} {g : ℂ → ℂ}
    {u : ℂ} (hγ : HasDerivAt γ u t) (hg : UnivalentOn unitDisk g)
    (ht : γ t ∈ unitDisk) :
    ‖deriv (logCutoff a κ ∘ g ∘ γ) t‖ ≤
      (if Real.exp (-κ) < ‖g (γ t)‖ ∧ ‖g (γ t)‖ < Real.exp (-a)
       then ((κ - a) * ‖g (γ t)‖)⁻¹ * ‖deriv g (γ t)‖ else 0) * ‖u‖ := by
  have hdg := (hg.1.2 _ ht).hasDerivAt
  have hcomp := (hdg.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t hγ
  have hb := cutoff_curve_deriv_le h hcomp
  rcases lt_or_ge (Real.exp (-κ)) ‖g (γ t)‖ with h₁ | h₁ <;>
    rcases lt_or_ge ‖g (γ t)‖ (Real.exp (-a)) with h₂ | h₂ <;>
    simpa [h₁, h₂, h₁.not_gt, h₂.not_gt, norm_mul, mul_assoc, mul_comm, mul_left_comm] using hb

private theorem koebe_omitted_bound {g : ℂ → ℂ} {p z : ℂ}
    (hg : UnivalentOn unitDisk g) (hp : p ∉ g '' unitDisk)
    (hz : z ∈ unitDisk) :
    ‖deriv g z‖ ≤ 2 * hyperbolicDensity unitDisk z * ‖g z - p‖ := by
  let f := fun w => g w - p
  have hf : UnivalentOn unitDisk f :=
    ⟨⟨hg.1.1, fun w hw => (hg.1.2 w hw).sub_const p⟩,
      fun w hw v hv he => hg.2 hw hv (sub_left_inj.mp he)⟩
  have ho : 0 ∉ f '' unitDisk := by
    rintro ⟨w, hw, he⟩
    exact hp ⟨w, hw, sub_eq_zero.mp he⟩
  have hn : f z ≠ 0 := fun he => ho ⟨z, hz, he⟩
  have hs : IsSimplyConnected unitDisk := by
    let : ContractibleSpace unitDisk := Metric.contractibleSpace_ball (by norm_num : (0 : ℝ) < 1)
    exact inferInstanceAs (SimplyConnectedSpace unitDisk)
  have hproper : unitDisk ≠ univ := by
    intro he
    have hmem : (1 : ℂ) ∈ unitDisk := he ▸ mem_univ _
    have : ‖(1 : ℂ)‖ < 1 := mem_ball_zero_iff.mp hmem
    simp at this
  have hb := logDeriv_bound hs hproper hf ho hz
  rw [hb.2, norm_div] at hb
  have hd : deriv f z = deriv g z := ((hg.1.2 _ hz).hasDerivAt.sub_const p).deriv
  rw [hd] at hb
  exact (div_le_iff₀ (norm_pos_iff.mpr hn)).mp hb.1

private theorem cutoff_speed_hyperbolic {a κ d₀ : ℝ} {g : ℂ → ℂ} {p z : ℂ}
    (hd₀ : 0 < d₀) (hd : d₀ ≤ κ - a) (hg : UnivalentOn unitDisk g)
    (hp : p ∉ g '' unitDisk) (hp' : ‖p‖ ≤ Real.exp (-κ)) (hz : z ∈ unitDisk) :
    (if Real.exp (-κ) < ‖g z‖ ∧ ‖g z‖ < Real.exp (-a)
       then ((κ - a) * ‖g z‖)⁻¹ * ‖deriv g z‖ else 0) ≤
      4 / d₀ * hyperbolicDensity unitDisk z := by
  have hh : 0 ≤ hyperbolicDensity unitDisk z := div_nonneg (by norm_num) (norm_nonneg _)
  split_ifs with ht
  · have hgz := (Real.exp_pos (-κ)).trans ht.1
    have hv : ‖g z - p‖ ≤ 2 * ‖g z‖ := by
      linarith [norm_sub_le (g z) p, hp'.trans ht.1.le]
    have hb := (koebe_omitted_bound hg hp hz).trans
      (mul_le_mul_of_nonneg_left hv (mul_nonneg (by norm_num) hh))
    rw [inv_mul_eq_div, div_mul_eq_mul_div,
      div_le_div_iff₀ (mul_pos (hd₀.trans_le hd) hgz) hd₀]
    calc
      ‖deriv g z‖ * d₀ ≤ (2 * hyperbolicDensity unitDisk z * (2 * ‖g z‖)) * d₀ :=
        mul_le_mul_of_nonneg_right hb hd₀.le
      _ ≤ _ := by
        have hn := mul_le_mul_of_nonneg_left hd
          (show 0 ≤ 4 * hyperbolicDensity unitDisk z * ‖g z‖ by positivity)
        convert hn using 1 <;> ring
  · positivity

theorem logCutoff_hyperbolicLipschitz :
    Specs.YeChenExp.MCutoffEnergy.logCutoff_hyperbolicLipschitz_type := by
  intro d₀ a κ g p hd₀ hd hg hp hp' x hx y hy
  have h := sub_pos.mp (hd₀.trans_le hd)
  have hK : 0 < (4 : ℝ) / d₀ := by positivity
  change _ ≤ ENNReal.ofReal (4 / d₀) *
    ⨅ γ : {γ : Path x y // PiecewiseC1 γ ∧ range γ ⊆ unitDisk}, hyperbolicLength unitDisk γ.val
  rw [ENNReal.mul_iInf_of_ne (by simp [hK]) ENNReal.ofReal_ne_top]
  refine le_iInf fun ⟨γ, hc, hm⟩ => ?_
  let F := logCutoff a κ ∘ g ∘ γ.extend
  let B (t : ℝ) := ENNReal.ofReal
    (4 / d₀ * (hyperbolicDensity unitDisk (γ.extend t) * ‖deriv γ.extend t‖))
  have hmem := path_extend_mem hm
  obtain ⟨n, ts, hts, h0, h1, hpieces⟩ := hc
  have hstep (i : Fin n) :
      ENNReal.ofReal |F (ts i.succ) - F (ts i.castSucc)| ≤
        ∫⁻ t in Ioc (ts i.castSucc) (ts i.succ), B t := by
    have hle := (hts (Fin.castSucc_lt_succ (i := i))).le
    refine (displacement_le_lintegral hle
      (cutoff_absContinuous h hle (hpieces i) hg (fun t _ => hmem t))).trans ?_
    rw [← restrict_Ioo_eq_restrict_Ioc]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have hdiff := ((hpieces i).differentiableOn (by norm_num) t (Ioo_subset_Icc_self ht)).differentiableAt (Icc_mem_nhds ht.1 ht.2)
    rw [← ofReal_norm]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ _ := cutoff_curve_speed h hdiff.hasDerivAt hg (hmem t)
      _ ≤ _ := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (cutoff_speed_hyperbolic hd₀ hd hg hp hp' (hmem t))
          (norm_nonneg _)
  have hsum (i : Fin (n + 1)) :
      ENNReal.ofReal |F (ts i) - F (ts 0)| ≤ ∫⁻ t in Ioc (ts 0) (ts i), B t := by
    induction i using Fin.induction with
    | zero => simp
    | succ i ih =>
      have ha := hts.monotone (Fin.zero_le i.castSucc)
      have hb := hts.monotone (Fin.castSucc_le_succ (i := i))
      rw [← Ioc_union_Ioc_eq_Ioc ha hb,
        lintegral_union measurableSet_Ioc (Ioc_disjoint_Ioc_of_le le_rfl)]
      calc
        _ ≤ ENNReal.ofReal (|F (ts i.castSucc) - F (ts 0)| +
            |F (ts i.succ) - F (ts i.castSucc)|) := by
          apply ENNReal.ofReal_le_ofReal
          rw [show F (ts i.succ) - F (ts 0) =
            (F (ts i.castSucc) - F (ts 0)) + (F (ts i.succ) - F (ts i.castSucc)) by ring]
          exact abs_add_le _ _
        _ ≤ _ := ENNReal.ofReal_add_le.trans (add_le_add ih (hstep i))
  have hf := hsum (Fin.last n)
  rw [h0, h1, restrict_Ioc_eq_restrict_Icc] at hf
  change _ ≤ ENNReal.ofReal (4 / d₀) * ∫⁻ t in Icc (0 : ℝ) 1,
    ENNReal.ofReal (hyperbolicDensity unitDisk (γ.extend t) * ‖deriv γ.extend t‖)
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  simpa [F, B, ENNReal.ofReal_mul hK.le] using hf

private theorem norm_strip_point {q η y t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) q) (hy : |y| ≤ η * (1 - q)) :
    ‖(t : ℂ) + (y : ℂ) * Complex.I‖ ≤ q + η * (1 - q) := by
  have hn := norm_add_le (t : ℂ) ((y : ℂ) * Complex.I)
  simp only [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg ht.1] at hn
  linarith [ht.2]

private theorem strip_point_mem {q η y t : ℝ} (hη : η ≤ 1 / 2) (hq : q < 1)
    (ht : t ∈ Icc (0 : ℝ) q) (hy : |y| ≤ η * (1 - q)) :
    (t : ℂ) + (y : ℂ) * Complex.I ∈ unitDisk := by
  apply mem_ball_zero_iff.mpr
  have hb := mul_le_mul_of_nonneg_right hη (sub_nonneg.mpr hq.le)
  linarith [norm_strip_point ht hy]

private theorem vertical_distance_bound {q η y c : ℝ} (hη₀ : 0 ≤ η) (hη : η ≤ 1 / 2)
    (hq : q < 1) (hc : c ∈ Icc (0 : ℝ) q) (hy : |y| ≤ η * (1 - q)) :
    hyperbolicDistance unitDisk (c : ℂ) ((c : ℂ) + (y : ℂ) * Complex.I) ≤
      ENNReal.ofReal (4 * η) := by
  let w : ℂ := (y : ℂ) * Complex.I
  let γ := Path.segment (c : ℂ) ((c : ℂ) + w)
  let L (s : ℝ) := (c : ℂ) + s • w
  have hL : ∀ s : ℝ, HasDerivAt L w s := by
    intro s
    simpa [L] using (((hasDerivAt_id s).smul_const w).const_add (c : ℂ))
  have hEq : EqOn γ.extend L (Icc (0 : ℝ) 1) := by
    intro s hs
    rw [Path.eqOn_extend_segment _ _ hs, AffineMap.lineMap_apply_module]
    simp [L, smul_add, sub_smul]
    abel
  have hseg (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : |s * y| ≤ η * (1 - q) := by
    rw [abs_mul, abs_of_nonneg hs.1]
    exact (mul_le_of_le_one_left (abs_nonneg y) hs.2).trans hy
  have hmem (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : γ.extend s ∈ unitDisk := by
    rw [hEq hs]
    simpa [L, w, Complex.real_smul, Complex.ofReal_mul, mul_assoc] using
      strip_point_mem hη hq hc (hseg s hs)
  have hrange : range γ ⊆ unitDisk := by
    rintro _ ⟨s, rfl⟩
    simpa only [Path.extend_apply _ s.property] using hmem s s.property
  have hcd : ContDiff ℝ 1 L := by dsimp [L]; fun_prop
  have hpc : PiecewiseC1 γ :=
    one_piece_path (hcd.contDiffOn.congr hEq)
  refine (iInf_le _ ⟨γ, hpc, hrange⟩).trans ?_
  change (∫⁻ s in Icc (0 : ℝ) 1,
    ENNReal.ofReal (hyperbolicDensity unitDisk (γ.extend s) * ‖deriv γ.extend s‖)) ≤ _
  rw [← restrict_Ioo_eq_restrict_Icc]
  calc
    _ ≤ ∫⁻ s in Ioo (0 : ℝ) 1, ENNReal.ofReal (4 * η) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      have hs' : s ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hs
      have hm := hmem s hs'
      have hder : deriv γ.extend s = w :=
        ((hL s).congr_of_eventuallyEq
          (Filter.eventuallyEq_of_mem (Icc_mem_nhds hs.1 hs.2) hEq)).deriv
      have hn : ‖γ.extend s‖ ≤ q + η * (1 - q) := by
        rw [hEq hs']
        simpa [L, w, Complex.real_smul, Complex.ofReal_mul, mul_assoc] using
          norm_strip_point hc (hseg s hs')
      have hden : (1 - q) / 2 ≤ 1 - ‖γ.extend s‖ ^ 2 := by
        have hh := mul_le_mul_of_nonneg_right hη (sub_nonneg.mpr hq.le)
        have hnorm := mem_ball_zero_iff.mp hm
        nlinarith [mul_nonneg (norm_nonneg (γ.extend s)) (sub_nonneg.mpr hnorm.le)]
      rw [hder, density_disk hm]
      apply ENNReal.ofReal_le_ofReal
      rw [div_mul_eq_mul_div, div_le_iff₀ (lt_of_lt_of_le (by linarith) hden)]
      have hw : ‖w‖ = |y| := by simp [w, Real.norm_eq_abs]
      rw [hw]
      nlinarith [mul_nonneg hη₀ (sub_nonneg.mpr hden)]
    _ = _ := by simp [Real.volume_Ioo]

theorem logCutoff_horizontalVariation :
    Specs.YeChenExp.MCutoffEnergy.logCutoff_horizontalVariation_type := by
  intro d₀ a κ q g p hd₀ hd hg hp hp' hq₀ hq h0 hqg y hy
  let η := cutoffStripWidth d₀
  have hη₀ : 0 ≤ η := le_min (by norm_num) (by positivity)
  have hη : η ≤ 1 / 2 := min_le_left _ _
  have hηd : η ≤ d₀ / 64 := min_le_right _ _
  have h := sub_pos.mp (hd₀.trans_le hd)
  refine ⟨fun t ht => strip_point_mem hη hq ht hy, ?_⟩
  have hmove (c : ℝ) (hc : c ∈ Icc (0 : ℝ) q) :
      |logCutoff a κ (g ((c : ℂ) + (y : ℂ) * Complex.I)) -
          logCutoff a κ (g (c : ℂ))| ≤ 1 / 4 := by
    have hc' : (c : ℂ) ∈ unitDisk := by
      simpa using strip_point_mem (y := 0) hη hq hc (by
        simpa using mul_nonneg hη₀ (sub_nonneg.mpr hq.le))
    have hb := (logCutoff_hyperbolicLipschitz hd₀ hd hg hp hp' _ hc'
      _ (strip_point_mem hη hq hc hy)).trans
      (mul_le_mul_right (vertical_distance_bound hη₀ hη hq hc hy) _)
    rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ 4 / d₀)] at hb
    apply ((ENNReal.ofReal_le_ofReal_iff (by norm_num : (0 : ℝ) ≤ 1 / 4)).mp _)
    refine hb.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [div_mul_eq_mul_div, div_le_iff₀ hd₀]
    linarith
  have hov : logCutoff a κ (g 0) = 0 := by
    have hr : Real.exp (-κ) < Real.exp (-a) := Real.exp_lt_exp.mpr (by linarith)
    simp [Specs.YeChenExp.MCutoffEnergy.logCutoff, not_le.mpr (hr.trans_le h0), h0]
  have hqv : logCutoff a κ (g (q : ℂ)) = 1 := by
    simp [Specs.YeChenExp.MCutoffEnergy.logCutoff, hqg]
  have hs := hmove 0 ⟨le_rfl, hq₀.le⟩
  have ht := hmove q ⟨hq₀.le, le_rfl⟩
  simp only [Complex.ofReal_zero, zero_add, hov, sub_zero] at hs
  rw [hqv] at ht
  linarith [(abs_le.mp hs).2, (abs_le.mp ht).1]

private theorem interval_cauchy_schwarz {q : ℝ} {f : ℝ → ℝ≥0∞}
    (hf : Measurable f) :
    (∫⁻ t in Ioc (0 : ℝ) q, f t) ^ 2 ≤
      (∫⁻ t in Ioc (0 : ℝ) q, f t ^ 2) * ENNReal.ofReal q := by
  have hp : Real.HolderConjugate 2 2 := by
    apply Real.holderConjugate_iff.mpr
    norm_num
  have hb := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict (Ioc (0 : ℝ) q))
    hp hf.aemeasurable (g := fun _ => 1) measurable_const.aemeasurable
  simp only [Pi.mul_apply, mul_one, lintegral_const, Measure.restrict_apply_univ,
    Real.volume_Ioc, sub_zero, ENNReal.rpow_two] at hb
  refine (pow_le_pow_left' hb 2).trans_eq ?_
  rw [mul_pow, ← ENNReal.rpow_mul_natCast, ← ENNReal.rpow_mul_natCast]
  norm_num

private theorem cutoff_slice_energy {a κ y q : ℝ} {g : ℂ → ℂ} (h : a < κ)
    (hq : 0 < q) (hg : UnivalentOn unitDisk g)
    (hm : ∀ t ∈ Icc (0 : ℝ) q, (t : ℂ) + (y : ℂ) * Complex.I ∈ unitDisk)
    (hv : 1 / 2 ≤ logCutoff a κ (g ((q : ℂ) + (y : ℂ) * Complex.I)) -
      logCutoff a κ (g ((y : ℂ) * Complex.I))) :
    ENNReal.ofReal (1 / (4 * q)) ≤
      ∫⁻ t in Icc (0 : ℝ) q,
        ENNReal.ofReal (‖deriv g ((t : ℂ) + (y : ℂ) * Complex.I)‖ ^ 2) *
          logCutoffEnergyDensity a κ (g ((t : ℂ) + (y : ℂ) * Complex.I)) := by
  let γ (t : ℝ) : ℂ := (t : ℂ) + (y : ℂ) * Complex.I
  let F := logCutoff a κ ∘ g ∘ γ
  have hc : ContDiffOn ℝ 1 γ (Icc (0 : ℝ) q) := by dsimp [γ]; fun_prop
  have ha : AbsolutelyContinuousOnInterval F 0 q :=
    cutoff_absContinuous h hq.le hc hg hm
  have hv' : ENNReal.ofReal (1 / 2) ≤ ∫⁻ t in Ioc (0 : ℝ) q, ‖deriv F t‖ₑ := by
    apply (ENNReal.ofReal_le_ofReal ?_).trans (displacement_le_lintegral hq.le ha)
    exact hv.trans (by simpa [F, γ] using le_abs_self (F q - F 0))
  have hs := (pow_le_pow_left' hv' 2).trans
    (interval_cauchy_schwarz (q := q) (measurable_deriv F).enorm)
  rw [← ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hs
  have hb := (ENNReal.div_le_iff_le_mul (Or.inl (by simp [hq])) (Or.inl ENNReal.ofReal_ne_top)).mpr hs
  rw [← ENNReal.ofReal_div_of_pos hq] at hb
  have hc0 : (1 / 2 : ℝ) ^ 2 / q = 1 / (4 * q) := by ring
  rw [hc0] at hb
  refine hb.trans ?_
  rw [← restrict_Ioc_eq_restrict_Icc]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  have hγ : HasDerivAt γ 1 t := by
    simpa [γ] using (Complex.ofRealCLM.hasFDerivAt.hasDerivAt (x := t)).add_const ((y : ℂ) * Complex.I)
  have hbound := cutoff_curve_speed h hγ hg (hm t ⟨ht.1.le, ht.2⟩)
  rw [norm_one, mul_one] at hbound
  let z := γ t
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
  change ENNReal.ofReal (‖deriv F t‖ ^ 2) ≤
    ENNReal.ofReal (‖deriv g z‖ ^ 2) * logCutoffEnergyDensity a κ (g z)
  unfold logCutoffEnergyDensity Specs.YeChenExp.MCutoffEnergy.logCutoffEnergyDensity
  split_ifs with hz
  · rw [ite_eq_left hz] at hbound
    rw [← ENNReal.ofReal_mul (sq_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    rw [← mul_pow, mul_comm ‖deriv g z‖]
    exact pow_le_pow_left₀ (norm_nonneg _) hbound _
  · rw [ite_eq_right hz] at hbound
    have he : ‖deriv F t‖ = 0 := le_antisymm hbound (norm_nonneg _)
    simp [he]

theorem logCutoff_imageEnergy : Specs.YeChenExp.MCutoffEnergy.logCutoff_imageEnergy_type := by
  classical
  intro d₀ a κ q g p hd₀ hd hg hp hp' hq₀ hq h0 hqg
  let b := cutoffStripWidth d₀ * (1 - q)
  have hb : 0 ≤ b := mul_nonneg (le_min (by norm_num) (by positivity))
    (sub_nonneg.mpr hq.le)
  have h := sub_pos.mp (hd₀.trans_le hd)
  let e := Complex.measurableEquivRealProd.symm
  have he (v : ℝ × ℝ) : e v = (v.1 : ℂ) + (v.2 : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [e]
  let D := Icc (0 : ℝ) q ×ˢ Icc (-b) b
  have hstrip (y : ℝ) (hy : y ∈ Icc (-b) b) :=
    logCutoff_horizontalVariation hd₀ hd hg hp hp' hq₀ hq h0 hqg y (abs_le.mpr hy)
  have hD : e '' D ⊆ unitDisk := by
    rintro z ⟨⟨t, y⟩, ⟨ht, hy⟩, rfl⟩
    exact he (t, y) ▸ (hstrip y hy).1 t ht
  have hU : MeasurableSet unitDisk := Metric.isOpen_ball.measurableSet
  let g₀ := unitDisk.piecewise g (fun _ => 0)
  have hgcont : ContinuousOn g unitDisk :=
    fun z hz => (hg.1.2 z hz).continuousAt.continuousWithinAt
  have hg₀ : Measurable g₀ := hgcont.measurable_piecewise continuous_const.continuousOn hU
  let E (z : ℂ) := ENNReal.ofReal (‖deriv g z‖ ^ 2) * logCutoffEnergyDensity a κ (g₀ z)
  have hE : Measurable E :=
    (((measurable_deriv g).norm.pow_const 2).ennreal_ofReal).mul
      ((cutoffEnergyDensity_measurable a κ).comp hg₀)
  change ENNReal.ofReal (b / (2 * q)) ≤
    ∫⁻ z in g '' unitDisk, logCutoffEnergyDensity a κ z ∂planeArea
  rw [conformal_change unitDisk unitDisk g hg.1 Subset.rfl hU.nullMeasurableSet hg.2]
  calc
    _ = ∫⁻ y in Icc (-b) b, ENNReal.ofReal (1 / (4 * q)) := by
      rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Icc,
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      ring
    _ ≤ ∫⁻ y in Icc (-b) b, ∫⁻ t in Icc (0 : ℝ) q, E (e (t, y)) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
      obtain ⟨hm, hv⟩ := hstrip y hy
      refine (cutoff_slice_energy h hq₀ hg hm hv).trans_eq ?_
      apply setLIntegral_congr_fun measurableSet_Icc
      intro t ht
      dsimp only
      rw [he]
      simp only [E, g₀, piecewise_eq_of_mem _ _ _ (hm t ht)]
    _ = ∫⁻ v in D, E (e v) ∂(volume : Measure ℝ).prod volume := by
      symm
      exact setLIntegral_prod_symm _ (hE.comp e.measurable).aemeasurable
    _ = ∫⁻ z in e '' D, E z ∂planeArea :=
      Complex.volume_preserving_equiv_real_prod.symm.setLIntegral_comp_emb
        e.measurableEmbedding E D
    _ ≤ ∫⁻ z in unitDisk, E z ∂planeArea := lintegral_mono_set hD
    _ = _ := by
      apply setLIntegral_congr_fun hU
      intro z hz
      simp only [E, g₀, piecewise_eq_of_mem _ _ _ hz]

end YeChenExp
