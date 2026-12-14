import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.ZBessel
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZPoisson
import Batteries.Tactic.OpenPrivate
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Measure.WithDensity

open MeasureTheory Set Filter
open scoped Topology Nat

namespace LocalUniformity.Eisenstein.Bessel

noncomputable section

def K : BesselSpec.KType := BesselSpec.K
def B : BesselSpec.BType := BesselSpec.B

open BesselSpec (logKernel)

private theorem continuous_logKernel (m n : ℕ) (w : ℂ) (x : ℝ) :
    Continuous (logKernel m n w x) := by
  unfold logKernel
  fun_prop

private theorem cosh_bounds (u : ℝ) : u ^ 2 / 4 ≤ Real.cosh u ∧
    Real.cosh u ≤ Real.exp |u| := by
  have hp := Real.exp_le_exp.mpr (le_abs_self u)
  have hn := Real.exp_le_exp.mpr (neg_le_abs u)
  have h := Real.pow_div_factorial_le_exp |u| (abs_nonneg u) 2
  norm_num [sq_abs] at h
  rw [Real.cosh_eq]
  constructor
  · rcases le_total 0 u with hu | hu
    · rw [abs_of_nonneg hu] at h
      linarith [Real.exp_pos (-u)]
    · rw [abs_of_nonpos hu] at h
      linarith [Real.exp_pos u]
  · linarith

private theorem norm_logKernel (m n : ℕ) (w : ℂ) (x u : ℝ) :
    ‖logKernel m n w x u‖ =
      (1 / 2 : ℝ) * |u| ^ m * (Real.cosh u) ^ n *
        Real.exp (w.re * u - x * Real.cosh u) := by
  simp only [logKernel, norm_mul, norm_pow, norm_div, norm_one, Complex.norm_ofNat,
    Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos (Real.cosh_pos u), Complex.norm_exp,
    Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, mul_zero, sub_zero]

private def majorant (m n : ℕ) (M a u : ℝ) : ℝ :=
  ((m.factorial : ℝ) / 2 * Real.exp (2 * (M + n + 1) ^ 2 / a)) *
    Real.exp (-(a / 8) * u ^ 2)

private theorem majorant_integrable (m n : ℕ) (M : ℝ) {a : ℝ} (ha : 0 < a) :
    Integrable (majorant m n M a) := by
  unfold majorant
  exact (integrable_exp_neg_mul_sq (show 0 < a / 8 by positivity)).const_mul _

private theorem norm_le_majorant (m n : ℕ) {w : ℂ} {M a x : ℝ}
    (hM : |w.re| ≤ M) (ha : 0 < a) (hx : a ≤ x) (u : ℝ) :
    ‖logKernel m n w x u‖ ≤ majorant m n M a u := by
  have hpow : |u| ^ m ≤ (m.factorial : ℝ) * Real.exp |u| := by
    have h := (div_le_iff₀ (show (0 : ℝ) < m.factorial by positivity)).mp
      (Real.pow_div_factorial_le_exp |u| (abs_nonneg u) m)
    simpa [mul_comm] using h
  have hc := cosh_bounds u
  have hcosh : Real.cosh u ^ n ≤ Real.exp ((n : ℝ) * |u|) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.cosh_pos u).le hc.2 _
  have hwu : w.re * u ≤ M * |u| := by
    calc
      w.re * u ≤ |w.re * u| := le_abs_self _
      _ = |w.re| * |u| := abs_mul _ _
      _ ≤ M * |u| := mul_le_mul_of_nonneg_right hM (abs_nonneg _)
  have hxc : a * (u ^ 2 / 4) ≤ x * Real.cosh u :=
    (mul_le_mul_of_nonneg_left hc.1 ha.le).trans
      (mul_le_mul_of_nonneg_right hx (Real.cosh_pos _).le)
  rw [norm_logKernel]
  calc
    _ ≤ (1 / 2 : ℝ) * ((m.factorial : ℝ) * Real.exp |u|) *
        Real.exp ((n : ℝ) * |u|) * Real.exp (w.re * u - x * Real.cosh u) := by
      gcongr
    _ = (m.factorial : ℝ) / 2 *
        Real.exp (|u| + (n : ℝ) * |u| + (w.re * u - x * Real.cosh u)) := by
      rw [Real.exp_add, Real.exp_add]
      ring
    _ ≤ majorant m n M a u := by
      unfold majorant
      rw [mul_assoc, ← Real.exp_add]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Real.exp_le_exp.mpr
      have hs : 0 ≤ (a * |u| - 4 * (M + (n : ℝ) + 1)) ^ 2 := sq_nonneg _
      have hdone :
          (M + (n : ℝ) + 1) * |u| - a * (u ^ 2 / 4) ≤
            2 * (M + n + 1) ^ 2 / a + -(a / 8) * u ^ 2 := by
        rw [← sub_nonneg]
        apply nonneg_of_mul_nonneg_left _ (show 0 < 8 * a by positivity)
        rw [mul_comm, show 8 * a * (2 * (M + n + 1) ^ 2 / a + -(a / 8) * u ^ 2 -
            ((M + (n : ℝ) + 1) * |u| - a * (u ^ 2 / 4))) =
            (a * |u| - 4 * (M + (n : ℝ) + 1)) ^ 2 by
          field_simp
          rw [← sq_abs u]
          ring]
        exact hs
      nlinarith

private theorem integrable_logKernel (m n : ℕ) (w : ℂ) {x : ℝ} (hx : 0 < x) :
    Integrable (logKernel m n w x) :=
  (majorant_integrable m n |w.re| hx).mono' (continuous_logKernel m n w x).aestronglyMeasurable
    (ae_of_all _ (norm_le_majorant m n le_rfl hx le_rfl))

private theorem exp_substitution_kernel (w : ℂ) (x u : ℝ) :
    Real.exp u • ((Real.exp (-x * (Real.exp u + (Real.exp u)⁻¹) / 2) : ℂ) *
      (Real.exp u : ℂ) ^ w / (Real.exp u : ℂ)) = (2 : ℂ) * logKernel 0 0 w x u := by
  have he : (Real.exp u : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos u).ne'
  have harg : -x * (Real.exp u + (Real.exp u)⁻¹) / 2 = -(x * Real.cosh u) := by
    rw [Real.cosh_eq, Real.exp_neg]
    ring
  rw [harg, Complex.real_smul, Complex.cpow_def_of_ne_zero he,
    Complex.ofReal_exp, Complex.log_exp (by simpa using neg_lt_zero.mpr Real.pi_pos)
      (by simpa using Real.pi_pos.le)]
  simp only [logKernel, pow_zero, mul_one, sub_eq_add_neg, Complex.exp_add,
    Complex.exp_neg]
  rw [Complex.ofReal_exp, Complex.ofReal_neg, Complex.exp_neg]
  field_simp

private theorem K_eq_integral (w : ℂ) (x : ℝ) :
    BesselSpec.K w x = ∫ u : ℝ, logKernel 0 0 w x u := by
  unfold BesselSpec.K
  rw [← integral_comp_exp]
  simp_rw [exp_substitution_kernel, integral_const_mul]
  ring

theorem absoluteConvergence : BesselSpec.absoluteConvergenceStatement := by
  intro w x hx
  apply (integrable_comp_exp _).mp
  simpa only [exp_substitution_kernel] using (integrable_logKernel 0 0 w hx).const_mul (2 : ℂ)

private theorem integral_hasDerivAt_arg (m n : ℕ) (w : ℂ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y : ℝ => ∫ u, logKernel m n w y u)
      (∫ u, logKernel m (n + 1) w x u) x := by
  have hn : Ioi (x / 2) ∈ 𝓝 x := Ioi_mem_nhds (by linarith)
  apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le hn
    (Eventually.of_forall fun y => (continuous_logKernel m n w y).aestronglyMeasurable)
    (integrable_logKernel m n w hx)
    (continuous_logKernel m (n + 1) w x).aestronglyMeasurable
    (ae_of_all _ fun u y hy =>
      norm_le_majorant m (n + 1) (M := |w.re|) le_rfl (by linarith) (le_of_lt hy) u)
    (majorant_integrable m (n + 1) |w.re| (by linarith)) ?_).2
  exact ae_of_all _ fun u y _ => by
    have h := ((Complex.ofRealCLM.hasDerivAt (x := y)).mul_const
      (Real.cosh u : ℂ)).const_sub (w * (u : ℂ))
    have hd := h.cexp.const_mul
      ((1 / 2 : ℂ) * (u : ℂ) ^ m * ((-Real.cosh u : ℝ) : ℂ) ^ n)
    convert hd using 1
    · simp [logKernel]
    · simp only [logKernel, pow_succ, Complex.ofRealCLM_apply, Complex.ofReal_one, one_mul,
        Complex.ofReal_neg, Complex.ofReal_mul]
      ring

private theorem integral_hasDerivAt_order (m n : ℕ) (w : ℂ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun v : ℂ => ∫ u, logKernel m n v x u)
      (∫ u, logKernel (m + 1) n w x u) w := by
  have hn : Metric.ball w (1 : ℝ) ∈ 𝓝 w := Metric.ball_mem_nhds w (by norm_num)
  have hb (v : ℂ) (hv : v ∈ Metric.ball w 1) : |v.re| ≤ ‖w‖ + 1 := by
    have hd : ‖v - w‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hv
    have ht := norm_add_le (v - w) w
    rw [sub_add_cancel] at ht
    exact (Complex.abs_re_le_norm _).trans (ht.trans (by linarith))
  apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le hn
    (Eventually.of_forall fun v => (continuous_logKernel m n v x).aestronglyMeasurable)
    (integrable_logKernel m n w hx)
    (continuous_logKernel (m + 1) n w x).aestronglyMeasurable
    (ae_of_all _ fun u v hv => norm_le_majorant (m + 1) n (hb v hv) hx le_rfl u)
    (majorant_integrable (m + 1) n (‖w‖ + 1) hx) ?_).2
  exact ae_of_all _ fun u v _ => by
    have h := ((hasDerivAt_id v).mul_const (u : ℂ)).sub_const (↑(x * Real.cosh u) : ℂ)
    have hd := h.cexp.const_mul
      ((1 / 2 : ℂ) * (u : ℂ) ^ m * ((-Real.cosh u : ℝ) : ℂ) ^ n)
    convert hd using 1
    · simp [logKernel]
    · simp only [logKernel, pow_succ, one_mul, id]
      ring

private theorem iteratedDeriv_K_arg (n : ℕ) (w : ℂ) :
    ∀ x : ℝ, 0 < x → iteratedDeriv n (BesselSpec.K w) x =
      ∫ u, logKernel 0 n w x u := by
  induction n with
  | zero => simpa using fun x (_ : 0 < x) => K_eq_integral w x
  | succ n ih =>
    intro x hx
    rw [iteratedDeriv_succ]
    apply HasDerivAt.deriv
    apply (integral_hasDerivAt_arg 0 n w hx).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hx] with y hy
    exact ih y hy

private theorem differentiableAt_iteratedDeriv_K_arg (n : ℕ) (w : ℂ) (x : ℝ) (hx : 0 < x) :
    DifferentiableAt ℝ (iteratedDeriv n (BesselSpec.K w)) x := by
  apply HasDerivAt.differentiableAt
  apply (integral_hasDerivAt_arg 0 n w hx).congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hx] with y hy
  exact iteratedDeriv_K_arg n w y hy

theorem regularity : BesselSpec.regularityStatement := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx w
    simp_rw [K_eq_integral]
    exact (integral_hasDerivAt_order 0 0 w hx).differentiableAt
  · intro w
    apply (contDiffOn_iff_continuousOn_differentiableOn_deriv
      (n := (⊤ : ℕ∞)) (isOpen_Ioi.uniqueDiffOn : UniqueDiffOn ℝ (Ioi (0 : ℝ)))).2
    have hdiff (m : ℕ) :
        DifferentiableOn ℝ (iteratedDerivWithin m (BesselSpec.K w) (Ioi 0)) (Ioi 0) :=
      DifferentiableOn.congr (f := iteratedDeriv m (BesselSpec.K w))
        (fun x hx => (differentiableAt_iteratedDeriv_K_arg m w x hx).differentiableWithinAt)
          (iteratedDerivWithin_of_isOpen isOpen_Ioi)
    exact ⟨fun m _ => (hdiff m).continuousOn, fun m _ => hdiff m⟩
  · intro m n w x hx
    simp_rw [iteratedDeriv_K_arg n _ x hx]
    induction m generalizing w with
    | zero => simp
    | succ m ih =>
      rw [iteratedDeriv_succ, funext ih]
      exact (integral_hasDerivAt_order m n w hx).deriv

theorem positivity : BesselSpec.positivityStatement := by
  intro w x hx
  have hi := integrable_logKernel 0 0 (w : ℂ) hx
  have hre : (∫ u, logKernel 0 0 (w : ℂ) x u).re = ∫ u, (logKernel 0 0 (w : ℂ) x u).re := (integral_re hi).symm
  have him : (∫ u, logKernel 0 0 (w : ℂ) x u).im = ∫ u, (logKernel 0 0 (w : ℂ) x u).im := (integral_im hi).symm
  rw [K_eq_integral, hre, him]
  have hr (u : ℝ) : logKernel 0 0 (w : ℂ) x u =
      ((1 / 2 : ℝ) * Real.exp (w * u - x * Real.cosh u) : ℝ) := by
    simp only [logKernel, pow_zero, mul_one, Complex.ofReal_mul, Complex.ofReal_div,
      Complex.ofReal_one, Complex.ofReal_ofNat, Complex.ofReal_exp, Complex.ofReal_sub]
  simp_rw [hr, Complex.ofReal_re, Complex.ofReal_im]
  refine ⟨?_, integral_zero _ _⟩
  have hfi : Integrable (fun u : ℝ => (logKernel 0 0 (w : ℂ) x u).re) :=
    (integrable_logKernel 0 0 (w : ℂ) hx).re
  simp only [hr, Complex.ofReal_re] at hfi
  rw [integral_pos_iff_support_of_nonneg (fun u => by positivity) hfi]
  simp [Function.support, Real.exp_ne_zero]

theorem compactConvergence : BesselSpec.compactConvergenceStatement := by
  intro m n W hW a b ha _ ε hε
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp hW.isBounded
  let g := majorant m n M a
  have hg : Integrable g := majorant_integrable m n M ha
  have hc := (aecover_Icc (μ := volume)
    (tendsto_neg_atTop_atBot : Tendsto (fun r : ℝ => -r) atTop atBot)
    (tendsto_id : Tendsto (fun r : ℝ => r) atTop atTop))
  have ht : Tendsto (fun r : ℝ => ∫ u in (Icc (-r) r)ᶜ, g u) atTop (𝓝 0) := by
    have hl := (tendsto_const_nhds (x := ∫ u, g u)).sub (hc.integral_tendsto_of_countably_generated hg)
    rw [sub_self] at hl
    refine hl.congr fun r => ?_
    exact (setIntegral_compl measurableSet_Icc hg).symm
  have hr := ht.eventually (gt_mem_nhds hε)
  obtain ⟨r, hr0, hre⟩ := ((eventually_ge_atTop (0 : ℝ)).and hr).exists
  refine ⟨r, hr0, fun w hw x hx => ⟨integrable_logKernel m n w (ha.trans_le hx.1), ?_⟩⟩
  apply lt_of_le_of_lt _ hre
  apply integral_mono_of_nonneg
    (ae_of_all _ fun _ => norm_nonneg _) hg.integrableOn
  exact ae_of_all _ (norm_le_majorant m n ((Complex.abs_re_le_norm _).trans (hM w hw)) ha hx.1)

theorem decay : BesselSpec.decayStatement := by
  intro w n
  let C : ℝ := ∫ u : ℝ, ‖logKernel 0 n w 1 u‖
  have hC : 0 ≤ C := integral_nonneg (fun _ => norm_nonneg _)
  refine ⟨(C + 1) * Real.exp 1, by positivity, ?_⟩
  intro x hx
  have hi := (integrable_logKernel 0 n w (by norm_num : (0 : ℝ) < 1)).norm
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  rw [iteratedDeriv_K_arg n w x hx0]
  calc
    ‖∫ u : ℝ, logKernel 0 n w x u‖ ≤ ∫ u : ℝ, ‖logKernel 0 n w x u‖ :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ u : ℝ, Real.exp (1 - x) * ‖logKernel 0 n w 1 u‖ := by
      apply integral_mono (integrable_logKernel 0 n w hx0).norm (hi.const_mul _)
      intro u
      change ‖logKernel 0 n w x u‖ ≤ Real.exp (1 - x) * ‖logKernel 0 n w 1 u‖
      rw [norm_logKernel, norm_logKernel]
      rw [mul_comm (Real.exp (1 - x)), mul_assoc (1 / 2 * |u| ^ 0 * Real.cosh u ^ n),
        ← Real.exp_add]
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (by positivity)
      nlinarith [mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr (Real.one_le_cosh u))]
    _ = Real.exp (1 - x) * C := integral_const_mul _ _
    _ ≤ (C + 1) * Real.exp 1 * Real.exp (-x) := by
      rw [sub_eq_add_neg, Real.exp_add]
      have h := mul_le_mul_of_nonneg_left (show C ≤ C + 1 by linarith)
        (show 0 ≤ Real.exp 1 * Real.exp (-x) by positivity)
      linarith

private theorem exp_cpow (u : ℝ) (v : ℂ) :
    (Real.exp u : ℂ) ^ v = Complex.exp (v * (u : ℂ)) := by
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast (Real.exp_pos u).ne'),
    ← Complex.ofReal_log (Real.exp_pos u).le, Real.log_exp, mul_comm]

private theorem cpow_sub_one (r : ℝ) (hr : 0 < r) (v : ℂ) :
    (r : ℂ) ^ (v - 1) * (r : ℂ) = (r : ℂ) ^ v := by
  nth_rewrite 2 [← Complex.cpow_one (r : ℂ)]
  rw [← Complex.cpow_add _ _ (by exact_mod_cast hr.ne'), sub_add_cancel]

private def logGamma (a : ℂ) (u : ℝ) : ℂ :=
  Complex.exp (a * (u : ℂ) - (Real.exp u : ℂ))

private theorem logGamma_substitution (a : ℂ) (u : ℝ) :
    Real.exp u • ((Real.exp u : ℂ) ^ (a - 1) * (Real.exp (-Real.exp u) : ℂ)) =
      logGamma a u := by
  rw [Complex.real_smul, ← mul_assoc, mul_comm (Real.exp u : ℂ), cpow_sub_one _ (Real.exp_pos u),
    exp_cpow, logGamma, Complex.exp_sub, div_eq_mul_inv, ← Complex.exp_neg, ← Complex.ofReal_neg,
    ← Complex.ofReal_exp]

private theorem integrable_logGamma {a : ℂ} (ha : 0 < a.re) :
    Integrable (logGamma a) := by
  have h := (integrable_comp_exp
    (fun t : ℝ => (t : ℂ) ^ (a - 1) * (Real.exp (-t) : ℂ))).mpr
      (by simpa only [mul_comm] using Complex.GammaIntegral_convergent ha)
  simpa only [logGamma_substitution] using h

private theorem integral_logGamma {a : ℂ} (ha : 0 < a.re) :
    ∫ u, logGamma a u = Complex.Gamma a := by
  rw [Complex.Gamma_eq_integral ha, Complex.GammaIntegral, ← integral_comp_exp]
  simp_rw [mul_comm ((Real.exp _ : ℝ) : ℂ), logGamma_substitution]

/-- The logarithms of the two Gamma variables are y+u and y-u. -/
private def gammaCoordinates (p : ℝ × ℝ) : ℝ × ℝ := (p.1 + p.2, p.1 - p.2)

private theorem map_gammaCoordinates :
    Measure.map gammaCoordinates (volume.prod volume) =
      ENNReal.ofReal (1 / 2) • ((volume : Measure ℝ).prod volume) := by
  let A : ℝ × ℝ → ℝ × ℝ := fun p => (p.1 + p.2, p.2)
  let D : ℝ × ℝ → ℝ × ℝ := Prod.map id (fun t : ℝ => -2 * t)
  let S : ℝ × ℝ → ℝ × ℝ := fun p => (p.1, p.1 + p.2)
  let μ := (volume : Measure ℝ).prod (volume : Measure ℝ)
  have hA : MeasurePreserving A μ μ := measurePreserving_add_prod _ _
  have hS : MeasurePreserving S μ μ := measurePreserving_prod_add _ _
  have hD : Measurable D := by unfold D; fun_prop
  have hDmap : Measure.map D μ = ENNReal.ofReal (1 / 2) • μ := by
    have hd : Measurable (fun t : ℝ => -2 * t) := by fun_prop
    unfold D μ
    rw [← Measure.map_prod_map _ _ measurable_id hd, Measure.map_id,
      Real.map_volume_mul_left (by norm_num), Measure.prod_smul_right]
    norm_num
  change Measure.map gammaCoordinates μ = _
  have he : gammaCoordinates = S ∘ D ∘ A := by
    funext p
    apply Prod.ext <;> simp [gammaCoordinates, A, D, S]
    ring
  rw [he, ← Measure.map_map hS.measurable (hD.comp hA.measurable),
    ← Measure.map_map hD hA.measurable, hA.map_eq, hDmap,
    Measure.map_smul _ hS.measurable.aemeasurable, hS.map_eq]

private theorem logGamma_pair {a b : ℂ} (ha : 0 < a.re) (hb : 0 < b.re) :
    let H := fun p : ℝ × ℝ => logGamma a (p.1 + p.2) * logGamma b (p.1 - p.2)
    Integrable H (volume.prod volume) ∧
      (∫ y : ℝ, ∫ u : ℝ, H (y, u)) = (1 / 2 : ℂ) * Complex.Gamma a * Complex.Gamma b := by
  let F := fun p : ℝ × ℝ => logGamma a p.1 * logGamma b p.2
  have hF : Integrable F (volume.prod volume) :=
    (integrable_logGamma ha).mul_prod (integrable_logGamma hb)
  have hmeas : Measurable gammaCoordinates := by unfold gammaCoordinates; fun_prop
  have hmap : Integrable F (Measure.map gammaCoordinates (volume.prod volume)) := by
    rw [map_gammaCoordinates]
    exact hF.smul_measure (by simp)
  have hH : Integrable (F ∘ gammaCoordinates) (volume.prod volume) :=
    hmap.comp_aemeasurable hmeas.aemeasurable
  refine ⟨hH, ?_⟩
  change (∫ y : ℝ, ∫ u : ℝ, (F ∘ gammaCoordinates) (y, u)) = _
  rw [← integral_prod _ hH]
  change (∫ p, F (gammaCoordinates p) ∂(volume.prod volume)) = _
  rw [← integral_map hmeas.aemeasurable hmap.aestronglyMeasurable,
    map_gammaCoordinates, integral_smul_measure, ENNReal.toReal_ofReal (by norm_num),
    Complex.real_smul]
  unfold F
  rw [integral_prod_mul, integral_logGamma ha, integral_logGamma hb]
  push_cast
  ring

private theorem mellin_log_substitution (w v : ℂ) (y : ℝ) :
    Real.exp y • (K w (2 * Real.exp y) * ((2 * Real.exp y : ℝ) : ℂ) ^ (v - 1)) =
      (2 : ℂ) ^ (v - 2) * ∫ u : ℝ, logGamma ((v + w) / 2) (y + u) *
        logGamma ((v - w) / 2) (y - u) := by
  rw [K, K_eq_integral, Complex.real_smul, ← integral_const_mul]
  rw [← integral_mul_const, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with u
  rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg (by norm_num) (Real.exp_pos y).le]
  have hp : (2 : ℂ) ^ (v - 1) * (1 / 2) = (2 : ℂ) ^ (v - 2) := by
    have hh := cpow_sub_one 2 (by norm_num) (v - 1)
    push_cast at hh
    rw [show v - 1 - 1 = v - 2 by ring] at hh
    rw [← hh]
    ring
  have hexp : (Real.exp y : ℂ) * (Real.exp y : ℂ) ^ (v - 1) = Complex.exp (v * (y : ℂ)) := by
    rw [mul_comm, cpow_sub_one _ (Real.exp_pos y), exp_cpow]
  have he : Complex.exp (w * (u : ℂ) - ((2 * Real.exp y * Real.cosh u : ℝ) : ℂ)) *
        Complex.exp (v * (y : ℂ)) =
      logGamma ((v + w) / 2) (y + u) * logGamma ((v - w) / 2) (y - u) := by
    simp only [logGamma, ← Complex.exp_add]
    congr 1
    rw [Real.cosh_eq, Real.exp_add, Real.exp_sub, Real.exp_neg]
    rw [div_eq_mul_inv (Real.exp y)]
    push_cast
    ring
  simp only [logKernel, pow_zero, mul_one, Complex.ofReal_ofNat]
  rw [← he, ← hp, ← hexp]
  ring

theorem mellin : BesselSpec.mellinStatement := by
  intro v hv
  let w : ℂ := 1 / 3
  let a := (v + w) / 2
  let b := (v - w) / 2
  let f := fun x : ℝ => K w x * (x : ℂ) ^ (v - 1)
  change IntegrableOn f (Ioi 0) ∧ (∫ x in Ioi (0 : ℝ), f x) =
    (2 : ℂ) ^ (v - 2) * Complex.Gamma b * Complex.Gamma a
  have ha : 0 < a.re := by
    dsimp [a, w]
    norm_num [Complex.div_re, Complex.normSq_apply]
    linarith
  have hb : 0 < b.re := by
    dsimp [b, w]
    norm_num [Complex.div_re, Complex.normSq_apply]
    linarith
  obtain ⟨hi, hvalue⟩ := logGamma_pair ha hb
  have hscale := integrableOn_Ioi_comp_mul_left_iff f 0 (by norm_num : (0 : ℝ) < 2)
  rw [mul_zero] at hscale
  constructor
  · apply hscale.mp
    apply (integrable_comp_exp (fun x => f (2 * x))).mp
    simp only [f, mellin_log_substitution]
    exact hi.integral_prod_left.const_mul _
  · rw [← show (2 : ℝ) • (∫ x in Ioi (0 : ℝ), f (2 * x)) = ∫ x in Ioi (0 : ℝ), f x by
        simpa using integral_comp_mul_left_Ioi' f 0 (by norm_num : (0 : ℝ) < 2),
      ← integral_comp_exp]
    simp only [f, mellin_log_substitution, integral_const_mul, a, b] at hvalue ⊢
    rw [hvalue, Complex.real_smul]
    push_cast
    ring


open scoped FourierTransform
open private density density_pos frequency fourier_frequency from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZPoisson
open private lambda_re lambda_im from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZConventions

private theorem norm_lambda : ‖lambda‖ = Real.sqrt 3 := by
  rw [Complex.norm_def, Complex.normSq_apply, lambda_re, lambda_im]
  congr 1
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]

private theorem frequency_norm_sq (h : ℂ) : ‖frequency h‖ ^ 2 = 4 * ‖h / lambda‖ ^ 2 := by
  have hf : ‖frequency h‖ ^ 2 = density ^ 2 * ‖h‖ ^ 2 := by
    simp only [Complex.sq_norm, Complex.normSq_apply]
    change (density * h.im) * (density * h.im) + (density * h.re) * (density * h.re) = _
    ring
  rw [hf, norm_div, norm_lambda]
  unfold density
  ring

private def gaussianKernel (t : ℝ) (z : ℂ) : ℂ :=
  (Real.exp (-t * normSquared z) : ℂ)

private theorem gaussianKernel_cexp (t : ℝ) (z : ℂ) :
    gaussianKernel t z = Complex.exp (-(t : ℂ) * (‖z‖ : ℂ) ^ 2) := by
  simp [gaussianKernel, normSquared]

private theorem gaussianKernel_integrable {t : ℝ} (ht : 0 < t) :
    Integrable (gaussianKernel t) := by
  rw [show gaussianKernel t = _ from funext (gaussianKernel_cexp t)]
  simpa using GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
    (V := ℂ) (b := (t : ℂ)) (by simpa using ht) 0 0

private theorem integral_norm_gaussianKernel {t : ℝ} (ht : 0 < t) :
    ∫ z : ℂ, ‖gaussianKernel t z‖ = Real.pi / t := by
  simp only [gaussianKernel, normSquared, Complex.norm_of_nonneg (Real.exp_pos _).le]
  rw [GaussianFourier.integral_rexp_neg_mul_sq_norm ht, Complex.finrank_real_complex]
  norm_num

private theorem integral_gaussianKernel_mul_fourierKernel {t : ℝ} (ht : 0 < t) (h : ℂ) :
    (∫ z, gaussianKernel t z * fourierKernel z h) =
      (Real.pi / t * Real.exp (-((2 * Real.pi * ‖h / lambda‖) ^ 2) / t) : ℝ) := by
  have hf := fourier_frequency (gaussianKernel t) h
  rw [Eisenstein.fourier, haar, integral_smul_measure] at hf
  change (ENNReal.ofReal density).toReal • _ = _ at hf
  rw [ENNReal.toReal_ofReal density_pos.le] at hf
  have he := (smul_right_injective ℂ density_pos.ne') hf
  rw [he]
  rw [show gaussianKernel t = _ from funext (gaussianKernel_cexp t)]
  rw [fourier_gaussian_innerProductSpace (by simpa using ht), Complex.finrank_real_complex]
  have hdim : ((2 : ℕ) : ℂ) / 2 = 1 := by norm_num
  rw [hdim, Complex.cpow_one, ← Complex.ofReal_pow ‖frequency h‖ 2, frequency_norm_sq]
  push_cast
  congr 1
  congr 1
  ring

private def gammaKernel (s : ℂ) (r t : ℝ) : ℂ :=
  (t : ℂ) ^ (s - 1) * (Real.exp (-r * t) : ℂ)

private theorem integral_gammaKernel {s : ℂ} {r : ℝ} (hs : 0 < s.re) (hr : 0 < r) :
    ∫ t in Ioi 0, gammaKernel s r t = ((r⁻¹ : ℝ) : ℂ) ^ s * Complex.Gamma s := by
  simpa [gammaKernel, div_eq_mul_inv, neg_mul, Complex.ofReal_exp] using
    Complex.integral_cpow_mul_exp_neg_mul_Ioi hs hr

private theorem integrable_gammaKernel {s : ℂ} {r : ℝ} (hs : 0 < s.re) (hr : 0 < r) :
    IntegrableOn (gammaKernel s r) (Ioi 0) := by
  have h1 : IntegrableOn (gammaKernel s 1) (Ioi 0) := by
    apply (Complex.GammaIntegral_convergent hs).congr
    exact ae_of_all _ fun t => by simp [gammaKernel, mul_comm]
  have hscale := integrableOn_Ioi_comp_mul_left_iff (gammaKernel s 1) 0 hr
  rw [mul_zero] at hscale
  have h := hscale.mpr h1
  apply (h.const_mul (((r⁻¹ : ℝ) : ℂ) ^ (s - 1))).congr
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))] with t ht
  change 0 < t at ht
  simp only [gammaKernel, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hr.le ht.le,
    neg_mul, one_mul]
  rw [← mul_assoc, ← mul_assoc,
    ← Complex.mul_cpow_ofReal_nonneg (inv_nonneg.mpr hr.le) hr.le,
    ← Complex.ofReal_mul, inv_mul_cancel₀ hr.ne', Complex.ofReal_one, Complex.one_cpow, one_mul]

private theorem continuous_gaussianKernel : Continuous (fun p : ℝ × ℂ => gaussianKernel p.1 p.2) := by
  unfold gaussianKernel normSquared
  fun_prop

private theorem norm_fourierKernel (z h : ℂ) : ‖fourierKernel z h‖ = 1 := by
  simp [fourierKernel, phase, additivePhase, Complex.norm_exp, Complex.mul_re]

private theorem continuous_fourierKernel (h : ℂ) : Continuous (fun z => fourierKernel z h) := by
  unfold fourierKernel phase trace additivePhase
  fun_prop

private def laplaceKernel (s : ℂ) (y : ℝ) (h : ℂ) (p : ℝ × ℂ) : ℂ :=
  gammaKernel s (y ^ 2) p.1 * (gaussianKernel p.1 p.2 * fourierKernel p.2 h)

private theorem integrable_laplaceKernel {s : ℂ} {y : ℝ} (hs : 2 < s.re) (hy : 0 < y)
    (h : ℂ) : Integrable (laplaceKernel s y h) ((volume.restrict (Ioi 0)).prod volume) := by
  have hce : Continuous (gammaKernel s (y ^ 2)) := by
    unfold gammaKernel
    exact (Complex.continuous_ofReal_cpow_const (by simp; linarith)).mul (by fun_prop)
  have hcont : Continuous (laplaceKernel s y h) :=
    (hce.comp continuous_fst).mul
      (continuous_gaussianKernel.mul ((continuous_fourierKernel h).comp continuous_snd))
  apply (integrable_prod_iff hcont.aestronglyMeasurable).mpr
  constructor
  · filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))] with t ht
    exact (((gaussianKernel_integrable ht).mul_bdd (continuous_fourierKernel h).aestronglyMeasurable
      (ae_of_all _ (fun z => (norm_fourierKernel z h).le))).const_mul (gammaKernel s (y ^ 2) t))
  · have hpar : 0 < ((s.re : ℂ) - 1).re := by simp; linarith
    have hg := (integrable_gammaKernel hpar (pow_pos hy 2)).norm.const_mul Real.pi
    apply hg.congr
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))] with t ht
    change 0 < t at ht
    simp_rw [laplaceKernel, norm_mul, norm_fourierKernel, mul_one, integral_const_mul,
      integral_norm_gaussianKernel ht]
    have he : t ^ (s.re - 1) = t ^ (s.re - 1 - 1) * t := by
      conv_rhs => arg 2; rw [← Real.rpow_one t]
      rw [← Real.rpow_add ht]
      congr 1
      ring
    simp only [gammaKernel, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht,
      Complex.norm_of_nonneg (Real.exp_pos _).le, Complex.sub_re, Complex.one_re, Complex.ofReal_re]
    rw [he]
    field_simp

private theorem integral_laplaceKernel_t {s : ℂ} {y : ℝ} (hs : 0 < s.re) (hy : 0 < y)
    (h z : ℂ) :
    (∫ t in Ioi 0, laplaceKernel s y h (t, z)) =
      (Complex.Gamma s / ((normSquared z + y ^ 2 : ℝ) : ℂ) ^ s) * fourierKernel z h := by
  have hr : 0 < normSquared z + y ^ 2 := by unfold normSquared; positivity
  have he (t : ℝ) : gammaKernel s (y ^ 2) t * gaussianKernel t z =
      gammaKernel s (normSquared z + y ^ 2) t := by
    simp only [gammaKernel, gaussianKernel, mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]
    congr 3
    ring
  change (∫ t in Ioi 0, gammaKernel s (y ^ 2) t *
    (gaussianKernel t z * fourierKernel z h)) = _
  simp only [← mul_assoc, he, integral_mul_const, integral_gammaKernel hs hr, Complex.ofReal_inv,
    Complex.inv_cpow_ofReal_nonneg hr.le]
  ring

private theorem integral_laplaceKernel_z {s : ℂ} (y : ℝ) {t : ℝ} (ht : 0 < t) (h : ℂ) :
    (∫ z, laplaceKernel s y h (t, z)) =
      (Real.pi : ℂ) * ((t : ℂ) ^ ((s - 1) - 1) *
        (Real.exp (-(y ^ 2) * t - (2 * Real.pi * ‖h / lambda‖) ^ 2 / t) : ℂ)) := by
  simp_rw [laplaceKernel, integral_const_mul]
  rw [integral_gaussianKernel_mul_fourierKernel ht h, gammaKernel, Real.exp_sub]
  simp only [Complex.ofReal_mul, Complex.ofReal_div]
  rw [← cpow_sub_one t ht (s - 1)]
  have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have hE : (Real.exp ((2 * Real.pi * ‖h / lambda‖) ^ 2 / t) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.exp_pos _).ne'
  rw [show -((2 * Real.pi * ‖h / lambda‖) ^ 2) / t =
    -((2 * Real.pi * ‖h / lambda‖) ^ 2 / t) by ring, Real.exp_neg, Complex.ofReal_inv]
  field_simp

private theorem scaled_K (w : ℂ) {y k : ℝ} (hy : 0 < y) (hk : 0 < k) :
    (∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (w - 1) * (Real.exp (-(y ^ 2) * t - k ^ 2 / t) : ℂ)) =
      2 * ((k / y : ℝ) : ℂ) ^ w * K w (2 * k * y) := by
  let r := k / y
  have hr : 0 < r := div_pos hk hy
  let f := fun t : ℝ => (t : ℂ) ^ (w - 1) * (Real.exp (-(y ^ 2) * t - k ^ 2 / t) : ℂ)
  change (∫ t in Ioi 0, f t) = 2 * (r : ℂ) ^ w * _
  rw [← show r • (∫ t in Ioi (0 : ℝ), f (r * t)) = ∫ t in Ioi (0 : ℝ), f t by
    simpa using integral_comp_mul_left_Ioi' f 0 hr, Complex.real_smul, K, BesselSpec.K]
  rw [← mul_assoc, show 2 * (r : ℂ) ^ w * (1 / 2) = (r : ℂ) ^ w by ring]
  rw [← integral_const_mul, ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  change 0 < t at ht
  have harg : -(y ^ 2) * (r * t) - k ^ 2 / (r * t) =
      -(2 * k * y) * (t + t⁻¹) / 2 := by
    dsimp [r]
    field_simp
    ring
  simp only [f, harg, Complex.ofReal_mul,
    Complex.mul_cpow_ofReal_nonneg hr.le ht.le]
  have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  rw [← cpow_sub_one r hr w, ← cpow_sub_one t ht w]
  field_simp

theorem fourier : BesselSpec.fourierStatement := by
  intro s y h hs hy hh
  let f := fun z : ℂ => (y : ℂ) ^ s / ((normSquared z + y ^ 2 : ℝ) : ℂ) ^ s
  change Integrable f haar ∧ Eisenstein.fourier f h = _
  have hs0 : 0 < s.re := by linarith
  let c := (y : ℂ) ^ s / Complex.Gamma s
  have hγ := Complex.Gamma_ne_zero_of_re_pos hs0
  have hf (h' z : ℂ) : f z * fourierKernel z h' =
      c * ∫ t in Ioi 0, laplaceKernel s y h' (t, z) := by
    rw [integral_laplaceKernel_t hs0 hy]
    dsimp [f, c]
    rw [div_eq_mul_inv ((y : ℂ) ^ s) (Complex.Gamma s)]
    simp only [div_eq_mul_inv]
    calc
      _ = (y : ℂ) ^ s * (Complex.Gamma s)⁻¹ * Complex.Gamma s *
          (((normSquared z + y ^ 2 : ℝ) : ℂ) ^ s)⁻¹ * fourierKernel z h' := by
        have hc : (y : ℂ) ^ s * (Complex.Gamma s)⁻¹ * Complex.Gamma s = (y : ℂ) ^ s := by
          rw [mul_assoc, inv_mul_cancel₀ hγ, mul_one]
        rw [hc, mul_assoc]
      _ = _ := by ring
  constructor
  · have hi := (integrable_laplaceKernel hs hy 0).integral_prod_right.const_mul c
    unfold haar
    apply Integrable.smul_measure _ (by simp)
    apply hi.congr
    filter_upwards with z
    simpa [fourierKernel, phase, additivePhase, trace] using (hf 0 z).symm
  · rw [Eisenstein.fourier, haar, integral_smul_measure]
    change (ENNReal.ofReal density).toReal • _ = _
    rw [ENNReal.toReal_ofReal density_pos.le]
    simp_rw [hf h, integral_const_mul]
    rw [← integral_prod_symm _ (integrable_laplaceKernel hs hy h),
      integral_prod _ (integrable_laplaceKernel hs hy h)]
    let k := 2 * Real.pi * ‖h / lambda‖
    have hk : 0 < k := by
      have hlambda : lambda ≠ 0 := by rw [← norm_ne_zero_iff, norm_lambda]; positivity
      exact mul_pos (by positivity) (norm_pos_iff.mpr (div_ne_zero hh hlambda))
    have he : (∫ t in Ioi 0, ∫ z, laplaceKernel s y h (t, z)) =
        (Real.pi : ℂ) *
          ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ ((s - 1) - 1) *
            (Real.exp (-(y ^ 2) * t - k ^ 2 / t) : ℂ) := by
      rw [← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioi (fun t ht => integral_laplaceKernel_z y ht h)
    change _ = B s * (normSquared h : ℂ) ^ ((s - 1) / 2) * (y : ℂ) *
      K (s - 1) (4 * Real.pi * ‖h / lambda‖ * y)
    rw [he, scaled_K (s - 1) hy hk]
    have hn : k = (2 * Real.pi / Real.sqrt 3) * ‖h‖ := by
      dsimp [k]
      rw [norm_div, norm_lambda]
      ring
    have hnormpow : (normSquared h : ℂ) ^ ((s - 1) / 2) = (‖h‖ : ℂ) ^ (s - 1) := by
      rw [normSquared, pow_two, Complex.ofReal_mul,
        Complex.mul_cpow_ofReal_nonneg (norm_nonneg _) (norm_nonneg _),
        ← Complex.cpow_add _ _ (by exact_mod_cast (norm_pos_iff.mpr hh).ne')]
      congr 1
      ring
    have hyc : (y : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
    have hpow : (y : ℂ) ^ s * ((k / y : ℝ) : ℂ) ^ (s - 1) =
        (y : ℂ) * (k : ℂ) ^ (s - 1) := by
      rw [Complex.ofReal_div, Complex.div_cpow_ofReal_nonneg hk.le hy.le,
        ← cpow_sub_one y hy s]
      have hp : (y : ℂ) ^ (s - 1) ≠ 0 := by
        rw [Complex.cpow_def_of_ne_zero hyc]
        exact Complex.exp_ne_zero _
      field_simp
    have hsplit : (k : ℂ) ^ (s - 1) =
        ((2 * Real.pi / Real.sqrt 3 : ℝ) : ℂ) ^ (s - 1) * (‖h‖ : ℂ) ^ (s - 1) := by
      rw [hn, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg (by positivity) (norm_nonneg _)]
    have hkarg : 2 * k * y = 4 * Real.pi * ‖h / lambda‖ * y := by dsimp [k]; ring
    simp only [Complex.real_smul, B, BesselSpec.B]
    rw [hnormpow, ← hkarg]
    calc
      _ = ((density : ℂ) * Real.pi * 2 / Complex.Gamma s) *
          ((y : ℂ) ^ s * ((k / y : ℝ) : ℂ) ^ (s - 1)) * K (s - 1) (2 * k * y) := by
        dsimp [c]
        ring
      _ = _ := by
        rw [hpow, hsplit]
        unfold density
        push_cast
        ring

end
end LocalUniformity.Eisenstein.Bessel
