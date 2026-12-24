import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Disk
import MathGenome.Internal.RationalMapsRigidity.YeChenII.WeakAnalysis.Qcdefs
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Rigidity.ClWanderMoments
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped Topology ENNReal RealInnerProductSpace

namespace YeChenII

private theorem mem_unitDisk_norm {z : ℂ} : z ∈ unitDisk ↔ ‖z‖ < 1 := by
  change z ∈ Metric.ball 0 1 ↔ _
  simp [Metric.mem_ball, dist_zero_right]

private def cutoffArg (s : ℝ) (z : ℂ) : ℝ :=
  (1 - ‖z‖ ^ 2) * s⁻¹ - 1

private def diskCutoff (s : ℝ) (z : ℂ) : ℂ :=
  (Real.smoothTransition (cutoffArg s z) : ℂ)

private theorem cutoffArg_smooth (s : ℝ) : ContDiff ℝ (↑(⊤ : ℕ∞)) (cutoffArg s) :=
  ((contDiff_const.sub (contDiff_norm_sq ℝ)).mul contDiff_const).sub contDiff_const

private theorem diskCutoff_smooth (s : ℝ) : ContDiff ℝ (↑(⊤ : ℕ∞)) (diskCutoff s) :=
  Complex.ofRealCLM.contDiff.comp (Real.smoothTransition.contDiff.comp (cutoffArg_smooth s))

private theorem cutoff_eq_one {s : ℝ} (hs : 0 < s) {z : ℂ}
    (hz : ‖z‖ ^ 2 ≤ 1 - 2 * s) : diskCutoff s z = 1 := by
  have ha : 1 ≤ cutoffArg s z := by
    unfold cutoffArg
    rw [← div_eq_mul_inv]
    have := (le_div_iff₀ hs).2 (show 2 * s ≤ 1 - ‖z‖ ^ 2 by linarith)
    linarith
  simp [diskCutoff, Real.smoothTransition.one_of_one_le ha]

private theorem cutoff_support {s : ℝ} (hs : 0 < s) (j : ℕ) :
    tsupport (fun z => diskCutoff s z * z ^ j) ⊆
      Metric.closedBall 0 (Real.sqrt (1 - s)) := by
  refine closure_minimal (fun z hz => ?_) Metric.isClosed_closedBall
  have harg : 0 < cutoffArg s z := by
    by_contra! hn
    exact hz (by simp [diskCutoff, Real.smoothTransition.zero_of_nonpos hn])
  have hsq : ‖z‖ ^ 2 < 1 - s := by
    rw [cutoffArg, ← div_eq_mul_inv, sub_pos, lt_div_iff₀ hs] at harg
    linarith
  simpa [Metric.mem_closedBall, dist_zero_right] using
    (Real.le_sqrt_of_sq_le hsq.le)

private theorem cutoff_norm_le (s : ℝ) (z : ℂ) : ‖diskCutoff s z‖ ≤ 1 := by
  rw [diskCutoff, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.smoothTransition.nonneg _)]
  exact Real.smoothTransition.le_one _

private theorem transition_deriv_bound :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t : ℝ, ‖deriv Real.smoothTransition t‖ ≤ K := by
  have hcont : Continuous (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont.continuousOn
    (s := Icc (0 : ℝ) 1)
  refine ⟨max K 0, le_max_right _ _, fun t => ?_⟩
  have outside (c : ℝ) (heq : Real.smoothTransition =ᶠ[𝓝 t] fun _ => c) :
      ‖deriv Real.smoothTransition t‖ ≤ max K 0 := by
    rw [heq.deriv_eq, deriv_const, norm_zero]
    exact le_max_right _ _
  by_cases ht : t < 0
  · exact outside 0 ((eventually_lt_nhds ht).mono fun x hx =>
      Real.smoothTransition.zero_of_nonpos hx.le)
  · by_cases ht' : t ≤ 1
    · exact (hK t ⟨le_of_not_gt ht, ht'⟩).trans (le_max_left _ _)
    · exact outside 1 ((eventually_gt_nhds (lt_of_not_ge ht')).mono fun x hx =>
        Real.smoothTransition.one_of_one_le hx.le)

private theorem cutoff_partial_formula (s : ℝ) (z e : ℂ) :
    QcSpec.planePartial e (diskCutoff s) z =
      ((deriv Real.smoothTransition (cutoffArg s z) *
        (-(2 * ⟪z, e⟫) * s⁻¹) : ℝ) : ℂ) := by
  have harg := ((((hasStrictFDerivAt_norm_sq z).hasFDerivAt.const_sub (1 : ℝ)).mul_const s⁻¹).sub_const 1)
  have hstep : HasDerivAt Real.smoothTransition
      (deriv Real.smoothTransition (cutoffArg s z)) (cutoffArg s z) :=
    (Real.smoothTransition.contDiffAt (n := 1)).differentiableAt (by decide) |>.hasDerivAt
  have hcomp := Complex.ofRealCLM.hasFDerivAt.comp z (hstep.comp_hasFDerivAt z harg)
  unfold QcSpec.planePartial
  rw [show fderiv ℝ (diskCutoff s) z = _ from hcomp.fderiv]
  simp [innerSL_apply_apply, mul_comm, mul_left_comm]
  ring

private theorem dbar_cutoff_bound {K s : ℝ} (hK : 0 ≤ K)
    (hder : ∀ t, ‖deriv Real.smoothTransition t‖ ≤ K)
    (hs : 0 < s) {z : ℂ} (hz : z ∈ unitDisk) :
    ‖QcSpec.planeDbar (diskCutoff s) z‖ ≤ 2 * K / s := by
  have hzn := (mem_unitDisk_norm.1 hz).le
  have hpart (e : ℂ) (he : ‖e‖ = 1) :
      ‖QcSpec.planePartial e (diskCutoff s) z‖ ≤ 2 * K / s := by
    have hi : ‖⟪z, e⟫‖ ≤ 1 := by
      simpa [he] using (norm_inner_le_norm (𝕜 := ℝ) z e).trans (by rw [he, mul_one]; exact hzn)
    rw [cutoff_partial_formula, Complex.norm_real, norm_mul, norm_mul, norm_neg, norm_mul,
      Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), norm_inv, Real.norm_of_nonneg hs.le]
    calc
      _ ≤ K * (2 * 1 * s⁻¹) := by gcongr; exact hder _
      _ = 2 * K / s := by ring
  unfold QcSpec.planeDbar QcSpec.wirtingerBar
  rw [norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num]
  have hadd := norm_add_le (QcSpec.planePartial 1 (diskCutoff s) z)
    (Complex.I * QcSpec.planePartial Complex.I (diskCutoff s) z)
  rw [norm_mul, Complex.norm_I, one_mul] at hadd
  linarith [hpart 1 norm_one, hpart Complex.I Complex.norm_I]

private theorem dbar_cutoff_mul_pow (s : ℝ) (z : ℂ) (j : ℕ) :
    QcSpec.planeDbar (fun w => diskCutoff s w * w ^ j) z =
      QcSpec.planeDbar (diskCutoff s) z * z ^ j := by
  have hp : DifferentiableAt ℂ (fun w : ℂ => w ^ j) z := by fun_prop
  have hc := (diskCutoff_smooth s).differentiable (by simp) z
  have hpr : DifferentiableAt ℝ (fun w : ℂ => w ^ j) z := hp.restrictScalars ℝ
  have hp' := hp.hasDerivAt.hasFDerivAt.restrictScalars ℝ
  unfold QcSpec.planeDbar QcSpec.planePartial QcSpec.wirtingerBar
  have hpoly (e : ℂ) :
      fderiv ℝ (fun w : ℂ => w ^ j) z e = e * deriv (fun w : ℂ => w ^ j) z := by
    rw [hp'.fderiv]
    rfl
  rw [fderiv_fun_mul hc hpr]
  simp only [add_apply, smul_apply, smul_eq_mul, hpoly]
  linear_combination (diskCutoff s z * deriv (fun w : ℂ => w ^ j) z / 2) * Complex.I_sq

private theorem dbar_cutoff_eq_zero_inside {s : ℝ} (hs : 0 < s) {z : ℂ}
    (hz : ‖z‖ < 1 - 2 * s) : QcSpec.planeDbar (diskCutoff s) z = 0 := by
  have hlocal : diskCutoff s =ᶠ[𝓝 z] fun _ => (1 : ℂ) := by
    have hn : ∀ᶠ w : ℂ in 𝓝 z, ‖w‖ < 1 - 2 * s :=
      (continuous_norm.continuousAt.tendsto.eventually (eventually_lt_nhds hz))
    filter_upwards [hn] with w hw
    apply cutoff_eq_one hs
    have hw' : ‖w‖ ≤ 1 := by linarith
    exact (pow_le_of_le_one (norm_nonneg _) hw' (by decide : (2 : ℕ) ≠ 0)).trans
      (by simpa using hw.le)
  unfold QcSpec.planeDbar QcSpec.planePartial QcSpec.wirtingerBar
  rw [hlocal.fderiv_eq]
  simp

private def diskCollar (s : ℝ) : Set ℂ :=
  unitDisk \ Metric.ball 0 (1 - 2 * s)

private theorem area_diskCollar {s : ℝ} (hs : 0 < s) (hs' : s < 1 / 2) :
    planeArea.real (diskCollar s) ≤ 4 * Real.pi * s := by
  have hball (r : ℝ) (hr : 0 ≤ r) : planeArea.real (Metric.ball (0 : ℂ) r) =
      r ^ 2 * Real.pi := by
    change (volume (Metric.ball (0 : ℂ) r)).toReal = _
    rw [InnerProductSpace.volume_ball_of_dim_even (k := 1) (by simp),
      ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hr]
    simp [Real.pi_pos.le]
  unfold diskCollar
  change planeArea.real (Metric.ball (0 : ℂ) 1 \ Metric.ball 0 (1 - 2 * s)) ≤ _
  have hfinite : planeArea (Metric.ball (0 : ℂ) 1) ≠ ∞ :=
    (measure_ball_lt_top (μ := volume)).ne
  rw [measureReal_sdiff (Metric.ball_subset_ball (by linarith)) Metric.isOpen_ball.measurableSet
      hfinite,
    hball 1 zero_le_one, hball _ (by linarith)]
  nlinarith [mul_nonneg Real.pi_pos.le (sq_nonneg s)]

private theorem boundary_integral_bound {T : ℂ → ℂ} {K b s : ℝ} (j : ℕ)
    (hK : 0 ≤ K) (hder : ∀ t, ‖deriv Real.smoothTransition t‖ ≤ K)
    (hb : 0 ≤ b) (hs : 0 < s) (hs' : s < 1 / 2)
    (hT : ∀ z ∈ diskCollar s, ‖T z‖ ≤ b) :
    ‖∫ z in unitDisk, T z * QcSpec.planeDbar (fun w => diskCutoff s w * w ^ j) z
      ∂planeArea‖ ≤ b * (8 * K * Real.pi) := by
  have hfinite : planeArea unitDisk < ∞ := by
    change volume (Metric.ball (0 : ℂ) 1) < ∞
    exact measure_ball_lt_top
  have hmeas : MeasurableSet unitDisk := Metric.isOpen_ball.measurableSet
  simp_rw [dbar_cutoff_mul_pow]
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hmeas
      (show diskCollar s ⊆ unitDisk from sdiff_subset)]
  · calc
      _ ≤ (b * (2 * K / s)) * planeArea.real (diskCollar s) := by
        refine norm_setIntegral_le_of_norm_le_const
          (lt_of_le_of_lt (measure_mono sdiff_subset) hfinite) (fun z hz => ?_)
        have hj : ‖z‖ ^ j ≤ 1 := pow_le_one₀ (norm_nonneg _) (mem_unitDisk_norm.1 hz.1).le
        rw [norm_mul, norm_mul, norm_pow]
        calc
          _ ≤ b * ((2 * K / s) * 1) := by
            gcongr
            · exact hT z hz
            · exact dbar_cutoff_bound hK hder hs hz.1
          _ = _ := by ring
      _ ≤ (b * (2 * K / s)) * (4 * Real.pi * s) :=
        mul_le_mul_of_nonneg_left (area_diskCollar hs hs') (by positivity)
      _ = _ := by field_simp; ring
  · intro z hz
    have hz' : z ∈ Metric.ball (0 : ℂ) (1 - 2 * s) := by
      by_contra h
      exact hz.2 ⟨hz.1, h⟩
    have hn : ‖z‖ < 1 - 2 * s := by
      simpa [Metric.mem_ball, dist_zero_right] using hz'
    simp [dbar_cutoff_eq_zero_inside hs hn]

/-- Integration against the cutoffs converges to the original holomorphic moment. -/
private theorem tendsto_cutoff_pairing {ω : ℂ → ℂ}
    (hω : MemLp ω ⊤ (planeArea.restrict unitDisk)) (j : ℕ) :
    Tendsto (fun s => ∫ z in unitDisk, ω z * (diskCutoff s z * z ^ j) ∂planeArea)
      (𝓝[>] 0) (𝓝 (∫ z in unitDisk, ω z * z ^ j ∂planeArea)) := by
  have hmeas : MeasurableSet unitDisk := Metric.isOpen_ball.measurableSet
  have : IsFiniteMeasure (planeArea.restrict unitDisk) :=
    ⟨by rw [Measure.restrict_apply_univ]
        change volume (Metric.ball (0 : ℂ) 1) < ∞
        exact measure_ball_lt_top⟩
  apply tendsto_integral_filter_of_dominated_convergence (fun z => ‖ω z‖)
  · exact Eventually.of_forall fun s => hω.aestronglyMeasurable.mul
      (((diskCutoff_smooth s).continuous.mul (continuous_id.pow j)).aestronglyMeasurable)
  · refine Eventually.of_forall fun s => ?_
    filter_upwards [ae_restrict_mem hmeas] with z hz
    rw [norm_mul, norm_mul, norm_pow]
    have hj : ‖z‖ ^ j ≤ 1 := pow_le_one₀ (norm_nonneg _) (mem_unitDisk_norm.1 hz).le
    simpa using mul_le_mul_of_nonneg_left
      (mul_le_mul (cutoff_norm_le s z) hj (by positivity) zero_le_one) (norm_nonneg (ω z))
  · exact (hω.integrable (by simp)).norm
  · filter_upwards [ae_restrict_mem hmeas] with z hz
    have hzn := mem_unitDisk_norm.1 hz
    have hδ : 0 < (1 - ‖z‖ ^ 2) / 2 := by nlinarith [norm_nonneg z]
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0),
      eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds hδ)] with s hs hs'
    have hc := cutoff_eq_one hs (show ‖z‖ ^ 2 ≤ 1 - 2 * s by linarith)
    simp [hc]

private theorem tendsto_boundary_integral {T : ℂ → ℂ} {C : ℝ}
    (hT : ∀ z ∈ unitDisk, ‖T z‖ ≤ C * (1 - ‖z‖) * (1 + |Real.log (1 - ‖z‖)|))
    (j : ℕ) :
    Tendsto (fun s => ∫ z in unitDisk, T z *
        QcSpec.planeDbar (fun w => diskCutoff s w * w ^ j) z ∂planeArea)
      (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨K, hK, hder⟩ := transition_deriv_bound
  rw [Metric.tendsto_nhds]
  intro ε hε
  let b := ε / (8 * K * Real.pi + 1)
  have hb : 0 < b := by dsimp [b]; positivity
  let modulus : ℝ → ℝ := fun t => C * (t + |t * Real.log t|)
  have hm : Continuous modulus :=
    continuous_const.mul (continuous_id.add Real.continuous_mul_log.abs)
  have hm0 : modulus 0 = 0 := by simp [modulus]
  have hm_lt : ∀ᶠ t in 𝓝 (0 : ℝ), modulus t < b :=
    hm.continuousAt.tendsto.eventually (eventually_lt_nhds (show modulus 0 < b by rwa [hm0]))
  obtain ⟨δ, hδ, hmod⟩ := Metric.eventually_nhds_iff.mp hm_lt
  filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0),
    eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds (show 0 < (1 : ℝ) / 2 by norm_num)),
    eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds (show 0 < δ / 2 by positivity))]
    with s hs hs' hsδ
  have hspos : 0 < s := hs
  rw [dist_zero_right]
  refine (boundary_integral_bound j hK hder hb.le hspos hs' (fun z hz => ?_)).trans_lt ?_
  · have hzn := mem_unitDisk_norm.1 hz.1
    have hin : 1 - 2 * s ≤ ‖z‖ := by
      simpa [Metric.mem_ball, dist_zero_right] using hz.2
    have hτ : 0 ≤ 1 - ‖z‖ := by linarith
    have hsmall : modulus (1 - ‖z‖) < b := hmod (by
      rw [dist_zero_right, Real.norm_of_nonneg hτ]
      linarith)
    refine (hT z hz.1).trans ?_
    calc
      _ = modulus (1 - ‖z‖) := by dsimp [modulus]; rw [abs_mul, abs_of_nonneg hτ]; ring
      _ ≤ b := hsmall.le
  · dsimp [b]
    have hp : 0 ≤ 8 * K * Real.pi := by positivity
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
    nlinarith

theorem wander_moments : ClWanderMomentsSpec.wander_moments_type := by
  intro T ω _ hweak hω ⟨C, _, hdecay⟩ j
  have hleft := tendsto_cutoff_pairing hω j
  have hright := (tendsto_boundary_integral hdecay j).neg
  rw [neg_zero] at hright
  refine tendsto_nhds_unique hleft (hright.congr' ?_)
  filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)]
    with s hs
  have hspos : 0 < s := hs
  have hcompact := cutoff_support hspos j
  let φ : PlaneTest (⊤ : Opens ℂ) ℂ :=
    ⟨fun z => diskCutoff s z * z ^ j,
      (diskCutoff_smooth s).mul (contDiff_id.pow j),
      (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure hcompact, subset_univ _⟩
  have hsub : tsupport (φ : ℂ → ℂ) ⊆ unitDisk := by
    refine hcompact.trans (Metric.closedBall_subset_ball ?_)
    apply (Real.sqrt_lt' (by norm_num : (0 : ℝ) < 1)).2
    nlinarith
  exact (hweak.2.2.2 φ hsub).symm

end YeChenII
