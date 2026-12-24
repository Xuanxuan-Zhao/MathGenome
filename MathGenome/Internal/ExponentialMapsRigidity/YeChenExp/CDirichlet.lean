import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CDirichlet
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CircleParseval
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Area
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

noncomputable section

open Set MeasureTheory Function
open scoped ENNReal Topology

namespace YeChenExp

open Specs.YeChenExp.CDirichlet (dirichletEnergy_eq_tsum_type dirichletEnergy_sub_kernel_type dirichletEnergy_removed_type)
open Specs.YeChenExp.CircleParseval (coeff trace)

abbrev dirichletEnergy : (ℂ → ℂ) → ℝ≥0∞ := Specs.YeChenExp.CDirichlet.dirichletEnergy
abbrev dirichletKernel : ℂ → ℂ → ℂ := Specs.YeChenExp.CDirichlet.dirichletKernel

private theorem disk_open : IsOpen unitDisk := Metric.isOpen_ball

private theorem disk_mem (u : ℂ) : u ∈ unitDisk ↔ ‖u‖ < 1 := mem_ball_zero_iff

private theorem disk_zero : (0 : ℂ) ∈ unitDisk := (disk_mem _).2 (by simp)

private theorem analytic_on_disk {g : ℂ → ℂ} (hg : D12Complex.HolomorphicOn unitDisk g)
    {u : ℂ} (hu : u ∈ unitDisk) : AnalyticAt ℂ g u := by
  exact DifferentiableOn.analyticAt
    (fun x hx => (hg.2 x hx).differentiableWithinAt) (disk_open.mem_nhds hu)

private theorem polar_radius (r t : ℝ) :
    ‖(r : ℂ) * Complex.exp ((t : ℂ) * Complex.I)‖ = |r| := by
  simp [Complex.norm_exp_mul_I]

private theorem coeff_derivative (g : ℂ → ℂ) (n : ℕ) :
    coeff (deriv g) n = (n + 1 : ℂ) * coeff g (n + 1) := by
  simp only [coeff, iteratedDeriv_succ', Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
    Nat.cast_one]
  have h : (n + 1 : ℂ) ≠ 0 := by exact_mod_cast n.succ_ne_zero
  field_simp

private theorem angle_integral {g : ℂ → ℂ} (hg : D12Complex.HolomorphicOn unitDisk g)
    {r : ℝ} (hr : 0 ≤ r) (hr₁ : r < 1) :
    (∫⁻ t in Ioo (-Real.pi) Real.pi, ENNReal.ofReal (‖trace g r t‖ ^ 2)) =
      ENNReal.ofReal (2 * Real.pi) *
        ∑' n : ℕ, ENNReal.ofReal (‖coeff g n‖ ^ 2 * r ^ (2 * n)) := by
  let h : ℝ → ℝ := fun t => ‖trace g r t‖ ^ 2
  have hcont : Continuous h := by
    apply Continuous.pow _ _
    apply Continuous.norm
    apply continuous_iff_continuousAt.mpr
    intro t
    have ht : (r : ℂ) * Complex.exp ((t : ℂ) * Complex.I) ∈ unitDisk :=
      (disk_mem _).2 (by rw [polar_radius, abs_of_nonneg hr]; exact hr₁)
    have hp : ContinuousAt (fun u : ℝ => (r : ℂ) * Complex.exp ((u : ℂ) * Complex.I)) t := by
      fun_prop
    exact ContinuousAt.comp (f := fun u : ℝ => (r : ℂ) * Complex.exp ((u : ℂ) * Complex.I))
      (g := g) (hg.2 _ ht).continuousAt hp
  have hperiod : Periodic h (2 * Real.pi) := by
    intro t
    dsimp [h, trace]
    rw [Complex.ofReal_add, add_mul, Complex.exp_add]
    have he : Complex.exp (((2 * Real.pi : ℝ) : ℂ) * Complex.I) = 1 := by
      rw [Complex.exp_mul_I]
      rw [← Complex.ofReal_cos, ← Complex.ofReal_sin]
      simp
    rw [he, mul_one]
  have hshift := hperiod.intervalIntegral_add_eq (-Real.pi) 0
  rw [show -Real.pi + 2 * Real.pi = Real.pi by ring, zero_add] at hshift
  change (∫⁻ t in Ioo (-Real.pi) Real.pi, ENNReal.ofReal (h t)) = _
  rw [restrict_Ioo_eq_restrict_Ioc, ← ofReal_integral_eq_lintegral_ofReal
    (hcont.intervalIntegrable _ _).1 (ae_of_all _ fun t => sq_nonneg _),
    ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi),
    hshift]
  have hs := circleParseval g hg r hr hr₁
  have hs' := hs.mul_left (2 * Real.pi)
  rw [mul_inv_cancel_left₀ (by positivity : (2 * Real.pi) ≠ 0)] at hs'
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => mul_nonneg (sq_nonneg _) (pow_nonneg hr _))
    hs.summable, ← ENNReal.ofReal_mul (by positivity), ← tsum_mul_left, hs'.tsum_eq]

private theorem polar_disk_integral (f : ℂ → ℝ≥0∞)
    (hf : Measurable (unitDisk.indicator f)) :
    (∫⁻ z in unitDisk, f z ∂planeArea) =
      ∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal r *
        ∫⁻ t in Ioo (-Real.pi) Real.pi,
          f (Complex.polarCoord.symm (r, t)) := by
  let X := Ioo (0 : ℝ) 1 ×ˢ Ioo (-Real.pi) Real.pi
  have hX : ∀ p ∈ Complex.polarCoord.target,
      (Complex.polarCoord.symm p ∈ unitDisk ↔ p ∈ X) := by
    intro p hp
    rw [Complex.polarCoord_target] at hp
    rw [disk_mem, Complex.norm_polarCoord_symm, abs_of_pos hp.1]
    exact ⟨fun h => ⟨⟨hp.1, h⟩, hp.2⟩, fun h => h.1.2⟩
  rw [← lintegral_indicator disk_open.measurableSet, ← Complex.lintegral_comp_polarCoord_symm]
  have hsub : X ⊆ Complex.polarCoord.target := by
    rw [Complex.polarCoord_target]
    exact prod_mono (fun _ hp => hp.1) Subset.rfl
  have hmX : MeasurableSet X := measurableSet_Ioo.prod measurableSet_Ioo
  have htarget : MeasurableSet Complex.polarCoord.target := by
    rw [Complex.polarCoord_target]
    exact measurableSet_Ioi.prod measurableSet_Ioo
  calc
    _ = ∫⁻ p in Complex.polarCoord.target,
        X.indicator (fun p : ℝ × ℝ => ENNReal.ofReal p.1 * f (Complex.polarCoord.symm p)) p := by
      apply setLIntegral_congr_fun htarget
      intro p hp
      dsimp only
      by_cases hx : p ∈ X
      · rw [indicator_of_mem hx, indicator_of_mem ((hX p hp).2 hx)]
        rfl
      · rw [indicator_of_notMem hx, indicator_of_notMem (mt (hX p hp).1 hx), smul_zero]
    _ = ∫⁻ p in X, ENNReal.ofReal p.1 * f (Complex.polarCoord.symm p) := by
      rw [lintegral_indicator hmX, Measure.restrict_restrict hmX, inter_eq_left.mpr hsub]
    _ = _ := by
      rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
      have hmeas : AEMeasurable (fun p : ℝ × ℝ => f (Complex.polarCoord.symm p))
          ((volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioo (-Real.pi) Real.pi))) := by
        rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
        apply (hf.comp (by
          change Measurable (fun p : ℝ × ℝ => Complex.polarCoord.symm p)
          simp only [Complex.polarCoord_symm_apply]
          fun_prop : Measurable Complex.polarCoord.symm)).aemeasurable.congr
        filter_upwards [ae_restrict_mem hmX] with p hp
        exact indicator_of_mem ((hX p (hsub hp)).2 hp) _
      rw [lintegral_prod (fun p => ENNReal.ofReal p.1 * f (Complex.polarCoord.symm p))
        (measurable_fst.ennreal_ofReal.aemeasurable.mul hmeas)]
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem (measurableSet_Ioo : MeasurableSet (Ioo (0 : ℝ) 1))] with r hr
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

private theorem radial_monomial (a : ℝ) (ha : 0 ≤ a) (n : ℕ) :
    (∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal (2 * a * r ^ (2 * n + 1))) =
      ENNReal.ofReal (a / (n + 1)) := by
  have hc : Continuous (fun r : ℝ => 2 * a * r ^ (2 * n + 1)) := by fun_prop
  rw [restrict_Ioo_eq_restrict_Ioc, ← ofReal_integral_eq_lintegral_ofReal
    (hc.intervalIntegrable 0 1).1]
  · rw [← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_const_mul,
      integral_pow]
    congr 1
    push_cast
    simp
    have hn : (n + 1 : ℝ) ≠ 0 := by positivity
    have hn' : (2 + 2 * n : ℝ) ≠ 0 := by positivity
    field_simp
    ring
  · filter_upwards [ae_restrict_mem (measurableSet_Ioc : MeasurableSet (Ioc (0 : ℝ) 1))]
      with r hr
    exact mul_nonneg (mul_nonneg (by norm_num) ha) (pow_nonneg hr.1.le _)

theorem dirichletEnergy_eq_tsum : dirichletEnergy_eq_tsum_type := by
  intro g hg
  let d := deriv g
  have hd : D12Complex.HolomorphicOn unitDisk d :=
    ⟨disk_open, fun x hx => (analytic_on_disk hg hx).deriv.differentiableAt⟩
  classical
  have hdc : ContinuousOn d unitDisk :=
    fun z hz => (hd.2 z hz).continuousAt.continuousWithinAt
  have hcont : ContinuousOn (fun z => ENNReal.ofReal (‖d z‖ ^ 2)) unitDisk :=
    ENNReal.continuous_ofReal.comp_continuousOn (hdc.norm.pow _)
  change ENNReal.ofReal Real.pi⁻¹ *
    (∫⁻ z in unitDisk, ENNReal.ofReal (‖d z‖ ^ 2) ∂planeArea) = _
  rw [polar_disk_integral _ (hcont.measurable_piecewise continuousOn_const disk_open.measurableSet),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  calc
    _ = ∫⁻ r in Ioo (0 : ℝ) 1, ∑' n : ℕ,
          ENNReal.ofReal (2 * ‖coeff d n‖ ^ 2 * r ^ (2 * n + 1)) := by
      apply setLIntegral_congr_fun measurableSet_Ioo
      intro r hr
      have ha := angle_integral hd hr.1.le hr.2
      have hp (t : ℝ) : Complex.polarCoord.symm (r, t) =
          (r : ℂ) * Complex.exp ((t : ℂ) * Complex.I) := by
        rw [Complex.polarCoord_symm_apply, Complex.exp_mul_I,
          Complex.ofReal_cos, Complex.ofReal_sin]
      dsimp only
      simp_rw [hp]
      change ENNReal.ofReal Real.pi⁻¹ * (ENNReal.ofReal r *
        ∫⁻ t in Ioo (-Real.pi) Real.pi, ENNReal.ofReal (‖trace d r t‖ ^ 2)) = _
      rw [ha, ← mul_assoc, ← mul_assoc, ← ENNReal.tsum_mul_left]
      apply tsum_congr
      intro n
      rw [← ENNReal.ofReal_mul (inv_nonneg.mpr Real.pi_pos.le),
        ← ENNReal.ofReal_mul (mul_nonneg (inv_nonneg.mpr Real.pi_pos.le) hr.1.le),
        ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (inv_nonneg.mpr Real.pi_pos.le) hr.1.le)
          (by positivity))]
      congr 1
      rw [pow_succ]
      field_simp
      ring
    _ = _ := by
      rw [lintegral_tsum (fun n => (by fun_prop : Measurable (fun r : ℝ =>
        ENNReal.ofReal (2 * ‖coeff d n‖ ^ 2 * r ^ (2 * n + 1)))).aemeasurable)]
      apply tsum_congr
      intro n
      rw [radial_monomial _ (sq_nonneg _) n, coeff_derivative, norm_mul, ← Nat.cast_one (R := ℂ), ← Nat.cast_add, Complex.norm_natCast]
      push_cast
      congr 1
      have hn : (n + 1 : ℝ) ≠ 0 := by positivity
      field_simp

private theorem kernel_product_lt {w u : ℂ} (hw : w ∈ unitDisk) (hu : u ∈ unitDisk) :
    ‖star w * u‖ < 1 := by
  rw [norm_mul, norm_star]
  calc
    ‖w‖ * ‖u‖ ≤ ‖w‖ * 1 := mul_le_mul_of_nonneg_left ((disk_mem _).1 hu).le (norm_nonneg _)
    _ < 1 := by simpa using (disk_mem _).1 hw

private theorem kernel_hasDerivAt {w u : ℂ} (hw : w ∈ unitDisk) (hu : u ∈ unitDisk) :
    HasDerivAt (dirichletKernel w) (star w / (1 - star w * u)) u := by
  have hs : 1 - star w * u ∈ Complex.slitPlane := by
    apply Complex.mem_slitPlane_iff.mpr
    left
    simp only [Complex.sub_re, Complex.one_re]
    exact sub_pos.mpr ((Complex.re_le_norm _).trans_lt (kernel_product_lt hw hu))
  have h := ((Complex.hasDerivAt_log hs).comp u
    ((hasDerivAt_const u (1 : ℂ)).sub ((hasDerivAt_id u).const_mul (star w)))).neg
  convert h using 1
  · rfl
  · simp [div_eq_mul_inv, mul_comm]

private theorem kernel_holo {w : ℂ} (hw : w ∈ unitDisk) :
    D12Complex.HolomorphicOn unitDisk (dirichletKernel w) :=
  ⟨disk_open, fun _ hu => (kernel_hasDerivAt hw hu).differentiableAt⟩

private theorem kernel_zero (w : ℂ) : dirichletKernel w 0 = 0 := by
  simp [dirichletKernel, Specs.YeChenExp.CDirichlet.dirichletKernel]

private theorem kernel_coeff {w : ℂ} (hw : w ∈ unitDisk) (n : ℕ) :
    coeff (dirichletKernel w) n = (star w) ^ n / (n : ℂ) := by
  let b : ℕ → ℂ := fun n => (star w) ^ n / (n : ℂ)
  let p := FormalMultilinearSeries.ofScalars ℂ b
  have hp : HasFPowerSeriesOnBall (dirichletKernel w) p 0 1 := by
    refine ⟨?_, by simp, ?_⟩
    · have hb : ∀ j, ‖p j‖ * ((1 : NNReal) : ℝ) ^ j ≤ 1 := by
        intro j
        have hnorm : ‖p j‖ = ‖b j‖ := FormalMultilinearSeries.ofScalars_norm ℂ b j
        rw [hnorm]
        simp only [NNReal.coe_one, one_pow, mul_one, b, norm_div, norm_pow, norm_star,
          Complex.norm_natCast]
        rcases j.eq_zero_or_pos with rfl | hj
        · simp
        · apply div_le_one_of_le₀ _ (by positivity)
          exact (pow_le_one₀ (norm_nonneg _) ((disk_mem _).1 hw).le).trans (by exact_mod_cast hj)
      exact p.le_radius_of_bound 1 hb
    · intro u hu
      have hu' : u ∈ unitDisk := by
        apply (disk_mem _).2
        rw [Metric.mem_eball, edist_zero_right] at hu
        rw [← ofReal_norm, ← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff zero_lt_one] at hu
        exact hu
      rw [zero_add]
      change HasSum _ (-Complex.log (1 - star w * u))
      simpa only [p, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, b,
        zero_add, mul_pow, div_mul_eq_mul_div] using
          (Complex.hasSum_taylorSeries_neg_log (kernel_product_lt hw hu'))
  have he := (analytic_on_disk (kernel_holo hw) disk_zero).hasFPowerSeriesAt
    |>.eq_formalMultilinearSeries hp.hasFPowerSeriesAt
  have hb := congrArg (fun q : FormalMultilinearSeries ℂ ℂ ℂ => q.coeff n) he
  simpa only [p, b, FormalMultilinearSeries.coeff_ofScalars, coeff, div_eq_inv_mul] using hb

private def dirichletWeight (F : ℂ → ℂ) (n : ℕ) : ℝ :=
  (n + 1 : ℝ) * ‖coeff F (n + 1)‖ ^ 2

private theorem weight_nonneg (F : ℂ → ℂ) (n : ℕ) : 0 ≤ dirichletWeight F n := by
  unfold dirichletWeight
  positivity

private theorem weight_summable {F : ℂ → ℂ} (hF : D12Complex.HolomorphicOn unitDisk F)
    (hfinite : dirichletEnergy F < ⊤) : Summable (dirichletWeight F) := by
  have he : (∑' n, ENNReal.ofReal (dirichletWeight F n)) ≠ ⊤ :=
    (dirichletEnergy_eq_tsum F hF) ▸ hfinite.ne
  simpa only [ENNReal.toReal_ofReal (weight_nonneg F _)] using ENNReal.summable_toReal he

private theorem energy_of_sum {F : ℂ → ℂ} (hF : D12Complex.HolomorphicOn unitDisk F)
    {a : ℝ} (h : HasSum (dirichletWeight F) a) :
    dirichletEnergy F = ENNReal.ofReal a := by
  calc
    _ = ∑' n, ENNReal.ofReal (dirichletWeight F n) := dirichletEnergy_eq_tsum F hF
    _ = _ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (weight_nonneg F) h.summable, h.tsum_eq]

private theorem kernel_self_re {w : ℂ} (hw : w ∈ unitDisk) :
    (dirichletKernel w w).re = -Real.log (1 - ‖w‖ ^ 2) := by
  have hr : 0 ≤ 1 - ‖w‖ ^ 2 := sub_nonneg.mpr (pow_le_one₀ (norm_nonneg _) ((disk_mem _).1 hw).le)
  change (-Complex.log (1 - star w * w)).re = _
  rw [Complex.neg_re, Complex.log_re, mul_comm (star w), show w * star w = (↑(‖w‖ ^ 2) : ℂ) from
    by simpa only [Complex.ofReal_pow, starRingEnd_apply] using Complex.mul_conj' w, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_of_nonneg hr]

private theorem taylor_hasSum_pos {F : ℂ → ℂ} (hF : D12Complex.HolomorphicOn unitDisk F)
    (hzero : F 0 = 0) {w : ℂ} (hw : w ∈ unitDisk) :
    HasSum (fun n : ℕ => coeff F (n + 1) * w ^ (n + 1)) (F w) := by
  have h := Complex.hasSum_taylorSeries_on_ball
    (fun x hx => (hF.2 x hx).differentiableWithinAt :
      DifferentiableOn ℂ F (Metric.ball 0 1)) hw
  apply (hasSum_nat_add_iff (f := fun n => coeff F n * w ^ n) 1).mpr
  simpa [coeff, hzero, smul_eq_mul, mul_comm, mul_left_comm] using h

private theorem kernel_weight_sum {w : ℂ} (hw : w ∈ unitDisk) :
    HasSum (dirichletWeight (dirichletKernel w)) (dirichletKernel w w).re := by
  have hk := (Complex.hasSum_taylorSeries_neg_log' (kernel_product_lt hw hw))
  apply (Complex.reCLM.hasSum hk).congr_fun
  intro n
  simp only [dirichletWeight, kernel_coeff hw, norm_div, norm_pow, norm_star,
    ← Nat.cast_one (R := ℂ), ← Nat.cast_add, Complex.norm_natCast, Complex.reCLM_apply]
  rw [mul_comm (star w), show w * star w = (↑(‖w‖ ^ 2) : ℂ) from by simpa only [Complex.ofReal_pow, starRingEnd_apply] using Complex.mul_conj' w,
    ← Complex.ofReal_natCast, ← Complex.ofReal_pow, ← Complex.ofReal_div, Complex.ofReal_re]
  push_cast
  have hn : (n + 1 : ℝ) ≠ 0 := by positivity
  field_simp
  ring

private theorem weight_sub {F : ℂ → ℂ} (hF : D12Complex.HolomorphicOn unitDisk F)
    {w : ℂ} (hw : w ∈ unitDisk) (n : ℕ) :
    dirichletWeight (fun u => F u - dirichletKernel w u) n =
      dirichletWeight F n + dirichletWeight (dirichletKernel w) n -
        2 * (coeff F (n + 1) * w ^ (n + 1)).re := by
  have hc : coeff (fun u => F u - dirichletKernel w u) (n + 1) =
      coeff F (n + 1) - coeff (dirichletKernel w) (n + 1) := by
    unfold coeff
    rw [iteratedDeriv_fun_sub (analytic_on_disk hF disk_zero).contDiffAt
      (analytic_on_disk (kernel_holo hw) disk_zero).contDiffAt, mul_sub]
  unfold dirichletWeight
  rw [hc, ← Complex.normSq_eq_norm_sq, Complex.normSq_sub,
    Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
  have hcross : (n + 1 : ℝ) *
      (coeff F (n + 1) * star (coeff (dirichletKernel w) (n + 1))).re =
        (coeff F (n + 1) * w ^ (n + 1)).re := by
    rw [kernel_coeff hw, star_div₀, star_pow, star_star]
    have hn : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast n.succ_ne_zero
    have he : ((n + 1 : ℝ) : ℂ) *
        (coeff F (n + 1) * (w ^ (n + 1) / star ((n + 1 : ℕ) : ℂ))) =
        coeff F (n + 1) * w ^ (n + 1) := by
      push_cast
      simp only [star_add, star_natCast, star_one]
      field_simp
    have := congrArg Complex.re he
    simpa only [Complex.re_ofReal_mul] using this
  change (n + 1 : ℝ) * (‖coeff F (n + 1)‖ ^ 2 + ‖coeff (dirichletKernel w) (n + 1)‖ ^ 2 -
    2 * (coeff F (n + 1) * star (coeff (dirichletKernel w) (n + 1))).re) = _
  linarith only [hcross]

theorem dirichletEnergy_sub_kernel : dirichletEnergy_sub_kernel_type := by
  intro F w hF hzero hfinite hw
  have hsub : D12Complex.HolomorphicOn unitDisk (fun u => F u - dirichletKernel w u) :=
    ⟨disk_open, fun u hu => (hF.2 u hu).sub ((kernel_holo hw).2 u hu)⟩
  have hFs := (weight_summable hF hfinite).hasSum
  have hFr := energy_of_sum hF hFs
  have hv := Complex.reCLM.hasSum (taylor_hasSum_pos hF hzero hw)
  have hsum := ((hFs.add (kernel_weight_sum hw)).sub (hv.mul_left 2)).congr_fun
    (weight_sub hF hw)
  change dirichletEnergy (fun u => F u - dirichletKernel w u) < ⊤ ∧
    (dirichletEnergy (fun u => F u - dirichletKernel w u)).toReal =
      (dirichletEnergy F).toReal - 2 * (F w).re + (dirichletKernel w w).re
  rw [energy_of_sum hsub hsum]
  constructor
  · exact ENNReal.ofReal_lt_top
  · rw [hFr, ENNReal.toReal_ofReal (tsum_nonneg (weight_nonneg F)),
      ENNReal.toReal_ofReal]
    · rw [Complex.reCLM_apply]
      ring
    · rw [← hsum.tsum_eq]
      exact tsum_nonneg (weight_nonneg _)

private theorem kernel_energy {w : ℂ} (hw : w ∈ unitDisk) :
    dirichletEnergy (dirichletKernel w) = ENNReal.ofReal (dirichletKernel w w).re :=
  energy_of_sum (kernel_holo hw) (kernel_weight_sum hw)

private theorem kernel_deriv_sq {z u : ℂ} (hz : z ∈ unitDisk) (hu : u ∈ unitDisk) :
    ‖deriv (dirichletKernel z) u‖ ^ 2 = ‖z‖ ^ 2 / ‖1 - star z * u‖ ^ 2 := by
  rw [(kernel_hasDerivAt hz hu).deriv, norm_div, norm_star, div_pow]

private theorem kernel_energy_as_weight {z : ℂ} (hz : z ∈ unitDisk) :
    dirichletEnergy (dirichletKernel z) =
      ENNReal.ofReal Real.pi⁻¹ * ∫⁻ u in unitDisk,
        ENNReal.ofReal (‖z‖ ^ 2 / ‖1 - star z * u‖ ^ 2) ∂planeArea := by
  change ENNReal.ofReal Real.pi⁻¹ * (∫⁻ u in unitDisk,
    ENNReal.ofReal (‖deriv (dirichletKernel z) u‖ ^ 2) ∂planeArea) = _
  congr 1
  apply setLIntegral_congr_fun disk_open.measurableSet
  intro u hu
  exact congrArg ENNReal.ofReal (kernel_deriv_sq hz hu)

/-- For a pole outside the closed disk, the squared derivative of the logarithmic
kernel is integrable over the disk. -/
theorem dirichletKernel_weight_integrable {z : ℂ} (hz : z ∈ unitDisk) :
    IntegrableOn (fun u => ‖z‖ ^ 2 / ‖1 - star z * u‖ ^ 2) unitDisk planeArea := by
  let W : ℂ → ℝ := fun u => ‖z‖ ^ 2 / ‖1 - star z * u‖ ^ 2
  change IntegrableOn W unitDisk planeArea
  have hover : dirichletEnergy (dirichletKernel z) =
      ENNReal.ofReal Real.pi⁻¹ * ∫⁻ u in unitDisk, ENNReal.ofReal (W u) ∂planeArea :=
    kernel_energy_as_weight hz
  have hWfin : (∫⁻ u in unitDisk, ENNReal.ofReal (W u) ∂planeArea) < ⊤ := by
    by_contra! hn
    have he : (∫⁻ u in unitDisk, ENNReal.ofReal (W u) ∂planeArea) = ⊤ := top_le_iff.mp hn
    have ht := hover
    rw [he, ENNReal.mul_top (by positivity), kernel_energy hz] at ht
    exact ENNReal.ofReal_ne_top ht
  have hWnn : ∀ u, 0 ≤ W u := fun _ => div_nonneg (sq_nonneg _) (sq_nonneg _)
  refine ⟨?_, (hasFiniteIntegral_iff_ofReal (ae_of_all _ hWnn)).mpr hWfin⟩
  apply ContinuousOn.aestronglyMeasurable _ disk_open.measurableSet
  apply continuousOn_const.div (by fun_prop)
  intro u hu
  have hden : 1 - star z * u ≠ 0 := by
    intro he
    have ht := kernel_product_lt hz hu
    rw [← sub_eq_zero.mp he, norm_one] at ht
    exact (lt_irrefl _ ht)
  positivity

theorem dirichletEnergy_removed : dirichletEnergy_removed_type := by
  intro D I J w hD hpair h0 hw _
  rcases hpair with ⟨hI, hJ, hmaps, hJmaps, hleft, hright⟩
  let z := I w
  let W : ℂ → ℝ := fun u => ‖z‖ ^ 2 / ‖1 - star z * u‖ ^ 2
  let F := dirichletKernel z ∘ I
  have hz : z ∈ unitDisk := hD (hmaps hw)
  have hF : D12Complex.HolomorphicOn unitDisk F :=
    ⟨disk_open, fun u hu =>
      ((kernel_holo hz).2 _ (hD (hmaps hu))).comp u (hI.2 u hu)⟩
  have hF0 : F 0 = 0 := by
    change dirichletKernel z (I 0) = 0
    rw [h0, kernel_zero]
  have hmeasD := hJ.1.measurableSet
  have hinj := hleft.injOn
  have himage : I '' unitDisk = D := by
    apply Subset.antisymm (mapsTo_iff_image_subset.mp hmaps)
    intro u hu
    exact ⟨J u, hJmaps hu, hright hu⟩
  have hover : dirichletEnergy (dirichletKernel z) =
      ENNReal.ofReal Real.pi⁻¹ * ∫⁻ u in unitDisk, ENNReal.ofReal (W u) ∂planeArea :=
    kernel_energy_as_weight hz
  have harea :
      dirichletEnergy F = ENNReal.ofReal Real.pi⁻¹ * ∫⁻ u in D, ENNReal.ofReal (W u) ∂planeArea := by
    have hs := conformal_change unitDisk unitDisk I hI Subset.rfl
      disk_open.measurableSet.nullMeasurableSet hinj (fun u => ENNReal.ofReal (W u))
    rw [himage] at hs
    change ENNReal.ofReal Real.pi⁻¹ *
      (∫⁻ u in unitDisk, ENNReal.ofReal (‖deriv F u‖ ^ 2) ∂planeArea) = _
    rw [hs]
    congr 1
    apply setLIntegral_congr_fun disk_open.measurableSet
    intro u hu
    dsimp only
    have hIz := hD (hmaps hu)
    have hchain := ((kernel_hasDerivAt hz hIz).comp u (hI.2 u hu).hasDerivAt).deriv
    change deriv F u = _ at hchain
    rw [hchain, norm_mul, mul_pow, mul_comm, ENNReal.ofReal_mul (sq_nonneg _)]
    congr 1
    simp only [W, norm_div, norm_star, div_pow]
  have hE_le : dirichletEnergy F ≤ dirichletEnergy (dirichletKernel z) := by
    rw [harea, hover]
    gcongr
  have hE_fin : dirichletEnergy F < ⊤ := by
    exact hE_le.trans_lt (by rw [kernel_energy hz]; exact ENNReal.ofReal_lt_top)
  have hWnn : ∀ u, 0 ≤ W u := fun _ => div_nonneg (sq_nonneg _) (sq_nonneg _)
  have hWint : IntegrableOn W unitDisk planeArea := dirichletKernel_weight_integrable hz
  have hoverR : (dirichletEnergy (dirichletKernel z)).toReal =
      Real.pi⁻¹ * ∫ u in unitDisk, W u ∂planeArea := by
    rw [hover, ← ofReal_integral_eq_lintegral_ofReal hWint (ae_of_all _ hWnn),
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
      ENNReal.toReal_ofReal (integral_nonneg (f := W) hWnn)]
  have hareaR : (dirichletEnergy F).toReal = Real.pi⁻¹ * ∫ u in D, W u ∂planeArea := by
    rw [harea, ← ofReal_integral_eq_lintegral_ofReal (hWint.mono_set hD) (ae_of_all _ hWnn),
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
      ENNReal.toReal_ofReal (integral_nonneg (f := W) hWnn)]
  have hkernelR : (dirichletEnergy (dirichletKernel z)).toReal = (dirichletKernel z z).re := by
    rw [kernel_energy hz, ENNReal.toReal_ofReal]
    rw [← (kernel_weight_sum hz).tsum_eq]
    exact tsum_nonneg (weight_nonneg _)
  have hsub := (dirichletEnergy_sub_kernel F w hF hF0 hE_fin hw).2
  have hlog :
      Real.log ((1 - ‖z‖ ^ 2) / (1 - ‖w‖ ^ 2)) =
        (dirichletKernel w w).re - (dirichletKernel z z).re := by
    rw [kernel_self_re hw, kernel_self_re hz, Real.log_div]
    · ring
    · exact (sub_pos.mpr (pow_lt_one₀ (norm_nonneg _) ((disk_mem _).1 hz) (by decide))).ne'
    · exact (sub_pos.mpr (pow_lt_one₀ (norm_nonneg _) ((disk_mem _).1 hw) (by decide))).ne'
  change Real.pi⁻¹ * (∫ u in unitDisk \ D, W u ∂planeArea) =
      Real.log ((1 - ‖z‖ ^ 2) / (1 - ‖w‖ ^ 2)) -
        (dirichletEnergy (fun u => F u - dirichletKernel w u)).toReal
  rw [setIntegral_sdiff hmeasD hWint hD, mul_sub, ← hoverR, ← hareaR, hkernelR, hlog, hsub]
  change _ = _ - ((dirichletEnergy F).toReal - 2 * (dirichletKernel z z).re + _)
  ring

end YeChenExp
