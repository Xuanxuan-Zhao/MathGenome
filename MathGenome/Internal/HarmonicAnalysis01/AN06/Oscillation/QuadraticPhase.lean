import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Oscillation.QuadraticPhase
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.DominatedConvergence

open Complex Filter MeasureTheory Set
open scoped Asymptotics ContDiff FourierTransform SchwartzMap Topology

namespace AN06.Oscillation

noncomputable section

private theorem inverse_fourier_integral (b : 𝓢(ℝ, ℂ)) (y : ℝ) :
    b y = ∫ ξ : ℝ, Complex.exp (I * (2 * (Real.pi : ℂ) * ξ) * y) * (𝓕 b) ξ := by
  calc
    b y = (𝓕⁻ ((𝓕 b : 𝓢(ℝ, ℂ)) : ℝ → ℂ)) y := by
      rw [← SchwartzMap.fourierInv_coe]
      simp
    _ = _ := by
      rw [Real.fourierInv_eq']
      apply integral_congr_ae
      refine Eventually.of_forall fun ξ => ?_
      simp only [Real.inner_apply, smul_eq_mul]
      push_cast
      ring_nf

private theorem norm_gaussian (A : ℂ) (y : ℝ) :
    ‖Complex.exp (-A * (y : ℂ) ^ 2)‖ = Real.exp (-A.re * y ^ 2) := by
  rw [Complex.norm_exp, ← ofReal_pow, mul_comm (-A), re_ofReal_mul, neg_re, mul_comm]

private theorem norm_dual_gaussian_le (A : ℂ) (hA : 0 ≤ A.re) (q : ℝ) :
    ‖Complex.exp (-((q : ℂ) ^ 2) / (4 * A))‖ ≤ 1 := by
  rw [Complex.norm_exp, ← Real.exp_zero, Real.exp_le_exp, ← ofReal_pow, ← ofReal_neg,
    Complex.div_re]
  have h : 0 ≤ (4 * A).re := by simpa [mul_re] using mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hA
  simp only [ofReal_re, ofReal_im, zero_mul, zero_div, add_zero, neg_mul, neg_div, neg_nonpos]
  exact div_nonneg (mul_nonneg (sq_nonneg q) h) (normSq_nonneg _)

private theorem integral_damped (b : 𝓢(ℝ, ℂ)) {A : ℂ} (hA : 0 < A.re) :
    (∫ y : ℝ, Complex.exp (-A * (y : ℂ) ^ 2) * b y) =
      ((Real.pi : ℂ) / A) ^ (1 / 2 : ℂ) *
        ∫ ξ : ℝ, Complex.exp (-((2 * (Real.pi : ℂ) * ξ) ^ 2) / (4 * A)) * (𝓕 b) ξ := by
  let f (y ξ : ℝ) :=
    (Complex.exp (-A * (y : ℂ) ^ 2) *
      Complex.exp (I * (2 * (Real.pi : ℂ) * ξ) * y)) * (𝓕 b) ξ
  have hf : Integrable (Function.uncurry f) ((volume : Measure ℝ).prod volume) := by
    have hbnd :
        Integrable (fun p : ℝ × ℝ => Real.exp (-A.re * p.1 ^ 2) * ‖(𝓕 b) p.2‖)
          ((volume : Measure ℝ).prod volume) :=
      (integrable_exp_neg_mul_sq hA).mul_prod ((𝓕 b).integrable.norm)
    refine hbnd.mono' ?_ ?_
    · change AEStronglyMeasurable (fun p : ℝ × ℝ => f p.1 p.2) _
      dsimp [f]
      fun_prop
    · refine Eventually.of_forall fun (p : ℝ × ℝ) => ?_
      obtain ⟨y, ξ⟩ := p
      change ‖f y ξ‖ ≤ Real.exp (-A.re * y ^ 2) * ‖(𝓕 b) ξ‖
      have hunit : ‖Complex.exp (I * (2 * (Real.pi : ℂ) * ξ) * y)‖ = 1 := by
        rw [show I * (2 * (Real.pi : ℂ) * ξ) * y =
          ((2 * Real.pi * ξ * y : ℝ) : ℂ) * I by push_cast; ring]
        exact norm_exp_ofReal_mul_I _
      simp only [f, norm_mul, norm_gaussian, hunit, mul_one, le_refl]
  calc
    _ = ∫ y : ℝ, ∫ ξ : ℝ, f y ξ := by
      apply integral_congr_ae
      refine Eventually.of_forall fun y => ?_
      change Complex.exp (-A * (y : ℂ) ^ 2) * b y = ∫ ξ : ℝ, f y ξ
      rw [inverse_fourier_integral b y, ← integral_const_mul]
      simp only [f, mul_assoc]
    _ = ∫ ξ : ℝ, ∫ y : ℝ, f y ξ := integral_integral_swap hf
    _ = _ := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      refine Eventually.of_forall fun ξ => ?_
      change (∫ y : ℝ, f y ξ) = _
      simp only [f, integral_mul_const]
      simp_rw [mul_comm (Complex.exp (-A * (_ : ℂ) ^ 2))]
      rw [fourierIntegral_gaussian hA, mul_assoc]

private theorem integral_undamped (b : 𝓢(ℝ, ℂ)) {a : ℂ} (ha : a.re = 0) (ha0 : a ≠ 0)
    (hslit : (Real.pi : ℂ) / a ∈ slitPlane) :
    (∫ y : ℝ, Complex.exp (-a * (y : ℂ) ^ 2) * b y) =
      ((Real.pi : ℂ) / a) ^ (1 / 2 : ℂ) *
        ∫ ξ : ℝ, Complex.exp (-((2 * (Real.pi : ℂ) * ξ) ^ 2) / (4 * a)) * (𝓕 b) ξ := by
  let l := 𝓝[Set.Ioi (0 : ℝ)] 0
  have hl : l.NeBot := by dsimp [l]; infer_instance
  have hpos : ∀ᶠ e in l, 0 < e := self_mem_nhdsWithin
  let A (e : ℝ) : ℂ := (e : ℂ) + a
  have hre (e : ℝ) : (A e).re = e := by simp [A, ha]
  have hlim : Tendsto A l (𝓝 a) := by
    have hc : ContinuousAt A 0 := by dsimp [A]; fun_prop
    simpa [A] using hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  have hleft :
      Tendsto (fun e => ∫ y : ℝ, Complex.exp (-A e * (y : ℂ) ^ 2) * b y) l
        (𝓝 (∫ y : ℝ, Complex.exp (-a * (y : ℂ) ^ 2) * b y)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun y => ‖b y‖)
    · refine Eventually.of_forall fun e => ?_
      fun_prop
    · filter_upwards [hpos] with e he
      refine Eventually.of_forall fun y => ?_
      rw [norm_mul, norm_gaussian, hre]
      apply mul_le_of_le_one_left (norm_nonneg _)
      rw [← Real.exp_zero, Real.exp_le_exp, neg_mul, neg_nonpos]
      positivity
    · exact b.integrable.norm
    · refine Eventually.of_forall fun y => ?_
      exact ((hlim.neg.mul_const _).cexp).mul_const _
  have hright :
      Tendsto (fun e =>
        ∫ ξ : ℝ, Complex.exp (-((2 * (Real.pi : ℂ) * ξ) ^ 2) / (4 * A e)) * (𝓕 b) ξ) l
        (𝓝 (∫ ξ : ℝ, Complex.exp (-((2 * (Real.pi : ℂ) * ξ) ^ 2) / (4 * a)) * (𝓕 b) ξ)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun ξ => ‖(𝓕 b) ξ‖)
    · refine Eventually.of_forall fun e => ?_
      fun_prop
    · filter_upwards [hpos] with e he
      refine Eventually.of_forall fun ξ => ?_
      rw [norm_mul]
      apply mul_le_of_le_one_left (norm_nonneg _)
      convert norm_dual_gaussian_le (A e) (by rw [hre]; exact he.le) (2 * Real.pi * ξ) using 1
      push_cast
      ring
    · exact (𝓕 b).integrable.norm
    · refine Eventually.of_forall fun ξ => ?_
      exact ((tendsto_const_nhds.div (hlim.const_mul _) (mul_ne_zero (by norm_num) ha0)).cexp).mul_const _
  have hpow : Tendsto (fun e => ((Real.pi : ℂ) / A e) ^ (1 / 2 : ℂ)) l
      (𝓝 (((Real.pi : ℂ) / a) ^ (1 / 2 : ℂ))) :=
    (continuousAt_cpow_const hslit).tendsto.comp (tendsto_const_nhds.div hlim ha0)
  apply tendsto_nhds_unique hleft
  refine (hpow.mul hright).congr' ?_
  filter_upwards [hpos] with e he
  exact (integral_damped b (by rwa [hre] : 0 < (A e).re)).symm

private theorem quadratic_fourier_error (g : 𝓢(ℝ, ℂ)) (k : ℝ) :
    ‖(∫ ξ : ℝ, Complex.exp (((k * ξ ^ 2 : ℝ) : ℂ) * I) * g ξ) -
      (∫ ξ : ℝ, g ξ)‖ ≤ |k| * ∫ ξ : ℝ, ξ ^ 2 * ‖g ξ‖ := by
  let F (ξ : ℝ) := Complex.exp (((k * ξ ^ 2 : ℝ) : ℂ) * I) * g ξ
  have hF : Integrable F := by
    refine g.integrable.norm.mono' (by dsimp [F]; fun_prop) ?_
    exact Eventually.of_forall fun ξ => by
      simp only [F, norm_mul, norm_exp_ofReal_mul_I, one_mul, le_refl]
  have hmoment : Integrable (fun ξ : ℝ => ξ ^ 2 * ‖g ξ‖) := by
    simpa only [Real.norm_eq_abs, sq_abs] using g.integrable_pow_mul volume 2
  change ‖(∫ ξ, F ξ) - ∫ ξ, g ξ‖ ≤ _
  rw [← integral_sub hF g.integrable, ← integral_const_mul]
  refine (norm_integral_le_integral_norm _).trans (integral_mono_ae (hF.sub g.integrable).norm
    (hmoment.const_mul _) (Eventually.of_forall fun ξ => ?_))
  change ‖F ξ - g ξ‖ ≤ |k| * (ξ ^ 2 * ‖g ξ‖)
  rw [show F ξ - g ξ = (Complex.exp (I * ((k * ξ ^ 2 : ℝ) : ℂ)) - 1) * g ξ by
    rw [sub_mul, one_mul, mul_comm I], norm_mul, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans_eq ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg ξ)]

private theorem quadratic_cpow (r : ℝ) (hr : 0 < r) (s : ℝ) (hs : s = -1 ∨ s = 1) :
    ((r : ℂ) * ((s : ℂ) * I)) ^ (1 / 2 : ℂ) =
      (Real.sqrt r : ℂ) * Complex.exp ((Real.pi : ℂ) * (s : ℂ) / 4 * I) := by
  have hn : ‖(s : ℂ) * I‖ = 1 := by
    rcases hs with rfl | rfl <;> simp
  have harg : arg ((s : ℂ) * I) = Real.pi * s / 2 := by
    rcases hs with rfl | rfl
    · simp [arg_neg_I, neg_div]
    · simp
  have hsn : (s : ℂ) * I ≠ 0 := by
    intro h
    simp [h] at hn
  rw [cpow_def_of_ne_zero (mul_ne_zero (ofReal_ne_zero.mpr hr.ne') hsn), Complex.log,
    arg_real_mul _ hr, norm_mul, hn, mul_one, norm_real, Real.norm_of_nonneg hr.le, harg,
    add_mul, Complex.exp_add, Real.sqrt_eq_rpow, Real.rpow_def_of_pos hr, ofReal_exp]
  push_cast
  congr 1
  congr 1
  ring

/-- The quadratic oscillatory integral has remainder of order `L ^ (-3 / 2)`. -/
theorem quadratic_phase : Specs.AN06.Oscillation.quadraticPhaseType := by
  unfold Specs.AN06.Oscillation.quadraticPhaseType
  intro b hb hcompact s hs
  let B := hcompact.toSchwartzMap hb
  let g : 𝓢(ℝ, ℂ) := 𝓕 B
  let M : ℝ := ∫ ξ : ℝ, ξ ^ 2 * ‖g ξ‖
  have hb0 : b 0 = ∫ ξ : ℝ, g ξ := by
    change B 0 = _
    simpa [g] using inverse_fourier_integral B 0
  apply Asymptotics.IsBigO.of_bound (Real.sqrt (2 * Real.pi) * (2 * Real.pi ^ 2 * M))
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
  let a : ℂ := -((L * s / 2 : ℝ) : ℂ) * I
  have ha : a.re = 0 := by simp [a, mul_re]
  have hL0 : (L : ℂ) ≠ 0 := ofReal_ne_zero.mpr hL.ne'
  have hs2 : (s : ℂ) ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have ha0 : a ≠ 0 := by
    dsimp [a]
    push_cast
    rcases hs with rfl | rfl <;> norm_num [hL0, I_ne_zero, div_ne_zero]
  have hp : (Real.pi : ℂ) / a = ((2 * Real.pi / L : ℝ) : ℂ) * ((s : ℂ) * I) := by
    apply (div_eq_iff ha0).2
    dsimp [a]
    push_cast
    field_simp
    ring_nf
    simp [hs2, I_sq]
  have hslit : (Real.pi : ℂ) / a ∈ slitPlane := by
    rw [hp, mem_slitPlane_iff]
    right
    simp only [mul_im, ofReal_re, ofReal_im, I_im, I_re, mul_one, zero_mul, mul_zero, add_zero]
    have hr : 0 < 2 * Real.pi / L := by positivity
    apply mul_ne_zero hr.ne'
    rcases hs with rfl | rfl <;> norm_num
  let k := -(2 * Real.pi ^ 2 * s / L)
  have hdual (ξ : ℝ) : -((2 * (Real.pi : ℂ) * ξ) ^ 2) / (4 * a) =
      ((k * ξ ^ 2 : ℝ) : ℂ) * I := by
    apply (div_eq_iff (mul_ne_zero (by norm_num) ha0)).2
    dsimp [a, k]
    push_cast
    field_simp
    ring_nf
    simp [hs2, I_sq]
  let c := (Real.sqrt (2 * Real.pi / L) : ℂ) *
    Complex.exp ((Real.pi : ℂ) * (s : ℂ) / 4 * I)
  have hidentity :
      (∫ y : ℝ, Complex.exp ((L : ℂ) * (s : ℂ) * (y : ℂ) ^ 2 / 2 * I) * b y) =
        c * ∫ ξ : ℝ, Complex.exp (((k * ξ ^ 2 : ℝ) : ℂ) * I) * g ξ := by
    have h := integral_undamped B ha ha0 hslit
    rw [hp, quadratic_cpow _ (by positivity) _ hs] at h
    simp_rw [hdual] at h
    rw [← h]
    apply integral_congr_ae
    refine Eventually.of_forall fun y => ?_
    change Complex.exp (_ * _ * (y : ℂ) ^ 2 / 2 * I) * b y =
      Complex.exp (-a * (y : ℂ) ^ 2) * b y
    dsimp [a]
    push_cast
    ring_nf
  have hcnorm : ‖c‖ = Real.sqrt (2 * Real.pi / L) := by
    dsimp [c]
    have hphase : (Real.pi : ℂ) * (s : ℂ) / 4 = ((Real.pi * s / 4 : ℝ) : ℂ) := by
      push_cast
      ring
    rw [norm_mul, hphase, norm_exp_ofReal_mul_I, mul_one, norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have hk : |k| = 2 * Real.pi ^ 2 / L := by
    have hsabs : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
    dsimp [k]
    rw [abs_neg, abs_div, abs_mul _ s, hsabs, mul_one, abs_of_pos hL, abs_of_nonneg (by positivity)]
  have hscale : Real.sqrt (2 * Real.pi / L) * (|k| * M) =
      (Real.sqrt (2 * Real.pi) * (2 * Real.pi ^ 2 * M)) * L ^ (-(3 / 2) : ℝ) := by
    rw [hk, Real.sqrt_div (by positivity), Real.sqrt_eq_rpow L]
    have hpowers : (L ^ (1 / 2 : ℝ))⁻¹ * L⁻¹ = L ^ (-(3 / 2) : ℝ) := by
      rw [← Real.rpow_neg hL.le, ← Real.rpow_neg_one, ← Real.rpow_add hL]
      norm_num
    rw [← hpowers]
    ring
  change ‖(∫ y : ℝ, Complex.exp ((L : ℂ) * (s : ℂ) * (y : ℂ) ^ 2 / 2 * I) * b y) -
    c * b 0‖ ≤ _
  rw [hidentity, hb0, ← mul_sub, norm_mul, hcnorm, Real.norm_of_nonneg (Real.rpow_nonneg hL.le _),
    ← hscale]
  exact mul_le_mul_of_nonneg_left (quadratic_fourier_error g k) (Real.sqrt_nonneg _)

end

end AN06.Oscillation
