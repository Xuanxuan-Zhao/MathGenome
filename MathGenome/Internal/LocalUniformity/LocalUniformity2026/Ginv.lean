import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Ginv
import Mathlib.Analysis.MellinInversion
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import MathGenome.Internal.FourierSobolev.P102.U3.Plancherel

open MeasureTheory Set
open scoped FourierTransform ContDiff

namespace LocalUniformity.Ginv

noncomputable section

open GinvSpec

private theorem twoPi_pos : 0 < 2 * Real.pi := by positivity

private theorem angular_eq_inv (b : ℝ → ℂ) (w : ℝ) :
    angularFourier b w = 𝓕⁻ b (w / (2 * Real.pi)) := by
  rw [angularFourier, Real.fourierInv_eq']
  apply integral_congr_ae
  filter_upwards with t
  rw [smul_eq_mul, mul_comm (Complex.exp _)]
  congr 2
  have h : 2 * Real.pi * (t * (w / (2 * Real.pi))) = t * w := by
    field_simp [twoPi_pos.ne']
  simp [mul_comm (w / _) t, h, Complex.ofReal_mul]

theorem gaussianTransform : gaussianTransformStatement := by
  intro ε v hε
  have hb : (-(ε : ℂ)).re < 0 := by simpa using hε
  have hs : ((Real.pi : ℂ) / (ε : ℂ)) ^ (1 / 2 : ℂ) =
      (Real.sqrt (Real.pi / ε) : ℂ) := by
    rw [← Complex.ofReal_div, ← show ((1 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) by norm_num,
      ← Complex.ofReal_cpow (by positivity : 0 ≤ Real.pi / ε)]
    congr 1
    rw [Real.sqrt_eq_rpow]
  convert integral_cexp_quadratic hb ((v : ℂ) * Complex.I) 0 using 2
  · ext w
    congr 1
    ring
  · rw [neg_neg, hs]
  · congr 1
    rw [mul_pow, Complex.I_sq]
    ring

theorem schwartzInversion : schwartzInversionStatement := by
  intro f x
  let F : SchwartzMap ℝ ℂ := 𝓕⁻ f
  have hF (w : ℝ) : angularFourier f w = F (w / (2 * Real.pi)) := by
    rw [angular_eq_inv, ← SchwartzMap.fourierInv_coe]
  refine ⟨?_, ?_⟩
  · rw [show angularFourier (f : ℝ → ℂ) = _ from funext hF]
    simpa [div_eq_mul_inv] using F.integrable.comp_mul_right' (inv_ne_zero twoPi_pos.ne')
  · have h := congrArg (fun g : SchwartzMap ℝ ℂ => g x)
      (show (𝓕 F : SchwartzMap ℝ ℂ) = f from FourierTransform.fourier_fourierInv_eq f)
    change (𝓕 F : SchwartzMap ℝ ℂ) x = f x at h
    rw [← h, SchwartzMap.fourier_coe, Real.fourier_eq']
    let g := fun w : ℝ => Complex.exp (↑(-2 * Real.pi * inner ℝ w x) * Complex.I) * F w
    change (∫ w : ℝ, g w) = _
    have hg (w : ℝ) : g (w / (2 * Real.pi)) =
        angularFourier f w * Complex.exp (-(x : ℂ) * (w : ℂ) * Complex.I) := by
      rw [hF]
      change Complex.exp (↑(-2 * Real.pi * inner ℝ (w / (2 * Real.pi)) x) * Complex.I) *
        F (w / (2 * Real.pi)) = _
      rw [mul_comm (F _)]
      have hh : -2 * Real.pi * inner ℝ (w / (2 * Real.pi)) x = -x * w := by
        simp only [Real.inner_apply]
        field_simp [twoPi_pos.ne']
      rw [hh]
      push_cast
      ring_nf
    simp_rw [← hg]
    rw [Measure.integral_comp_div, abs_of_pos twoPi_pos, smul_smul, one_div,
      inv_mul_cancel₀ twoPi_pos.ne', one_smul]

private theorem integral_sq_norm_eq_lpNorm_sq {f : ℝ → ℂ} (hf : AEStronglyMeasurable f volume) :
    (∫ x : ℝ, ‖f x‖ ^ 2) = lpNorm f 2 volume ^ 2 := by
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) hf]
  norm_num
  rw [← Real.sqrt_eq_rpow, Real.sq_sqrt (integral_nonneg fun x => by positivity)]

theorem plancherel : plancherelStatement := by
  intro b hb hb₂
  have hb₁ : Integrable b := by
    apply (integrableOn_iff_integrable_of_support_subset (subset_tsupport b)).1
    have : IsFiniteMeasure (volume.restrict (tsupport b)) :=
      ⟨by simpa using hb.measure_lt_top (μ := volume)⟩
    exact (hb₂.restrict (tsupport b)).integrable (by norm_num)
  let F := 𝓕 b
  have hF : Continuous F :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hb₁
  have hcompat : (𝓕 hb₂.toLp : Lp ℂ 2 volume) =ᵐ[volume] F := by
    exact (P102.U3.Plancherel.fourier_ae_integral hb₂.toLp
      (hb₁.congr hb₂.coeFn_toLp.symm)).trans
      (Filter.Eventually.of_forall (Real.fourier_congr_ae hb₂.coeFn_toLp))
  have hF₂ : MemLp F 2 := (Lp.memLp _).ae_eq hcompat
  have ha (w : ℝ) : angularFourier b w = F (w / (-(2 * Real.pi))) := by
    rw [angular_eq_inv, Real.fourierInv_eq_fourier_neg, div_neg]
  refine ⟨?_, ?_⟩
  · apply (memLp_two_iff_integrable_sq_norm ((hF.comp
      (continuous_id.div_const (-(2 * Real.pi)))).aestronglyMeasurable.congr
        (Filter.Eventually.of_forall fun w => (ha w).symm))).2
    simp_rw [ha, div_eq_mul_inv]
    exact ((memLp_two_iff_integrable_sq_norm hF₂.aestronglyMeasurable).1 hF₂).comp_mul_right'
      (inv_ne_zero (neg_ne_zero.mpr twoPi_pos.ne'))
  · simp_rw [ha]
    rw [Measure.integral_comp_div (fun w => ‖F w‖ ^ 2), abs_neg, abs_of_pos twoPi_pos,
      smul_eq_mul, integral_sq_norm_eq_lpNorm_sq hF₂.aestronglyMeasurable,
      integral_sq_norm_eq_lpNorm_sq hb₂.aestronglyMeasurable,
      ← toReal_eLpNorm, ← toReal_eLpNorm, ← eLpNorm_congr_ae hcompat,
      ← eLpNorm_congr_ae hb₂.coeFn_toLp, ← Lp.norm_def, ← Lp.norm_def]
    simp

theorem mellinConvergent : mellinConvergentStatement := by
  intro W hW s
  have h : IntegrableOn (fun x : ℝ => (x : ℂ) ^ (s - 1) • W x) (tsupport W) := by
    refine (ContinuousOn.fun_smul ?_ hW.1.continuous.continuousOn).integrableOn_compact'
      hW.2.1 (isClosed_tsupport W).measurableSet
    exact continuousOn_of_forall_continuousAt fun x hx =>
      (continuousAt_cpow_const (b := s - 1) (Complex.ofReal_mem_slitPlane.mpr (hW.2.2 hx))).comp Complex.continuous_ofReal.continuousAt
  have hs : Function.support (fun x : ℝ => (x : ℂ) ^ (s - 1) • W x) ⊆ tsupport W := by
    intro x hx
    by_contra hn
    apply hx
    change (x : ℂ) ^ (s - 1) • W x = 0
    rw [image_eq_zero_of_notMem_tsupport hn, smul_zero]
  exact ((integrableOn_iff_integrable_of_support_subset hs).1 h).integrableOn

private def logWeight (W : ℝ → ℂ) (p : ℝ × ℝ) : ℂ :=
  Real.exp (-p.1 * p.2) • W (Real.exp (-p.2))

private def logSupport (W : ℝ → ℂ) : Set ℝ :=
  (fun x : ℝ => -Real.log x) '' tsupport W

private theorem logSupport_compact {W : ℝ → ℂ} (hW : IsMellinTest W) :
    IsCompact (logSupport W) :=
  hW.2.1.image_of_continuousOn
    (continuousOn_of_forall_continuousAt fun _ hx =>
      (Real.continuousAt_log (ne_of_gt (hW.2.2 hx))).neg)

private theorem logWeight_smooth {W : ℝ → ℂ} (hW : IsMellinTest W) :
    ContDiff ℝ ∞ (logWeight W) := by
  unfold logWeight
  have := hW.1
  fun_prop

private theorem logWeight_support {W : ℝ → ℂ} (hW : IsMellinTest W) (c : ℝ) :
    tsupport (fun u => logWeight W (c, u)) ⊆ logSupport W := by
  apply closure_minimal _ (logSupport_compact hW).isClosed
  intro u hu
  have hWne : W (Real.exp (-u)) ≠ 0 := by
    intro h
    apply hu
    simp [logWeight, h]
  exact ⟨Real.exp (-u), subset_tsupport W hWne, by simp⟩

private theorem mellin_eq_logWeight_fourier (W : ℝ → ℂ) (s : ℂ) :
    mellinTransform W s = 𝓕 (fun u => logWeight W (s.re, u)) (s.im / (2 * Real.pi)) := by
  rw [mellinTransform, mellin_eq_fourier]
  rfl

private theorem verticalIntegrable_mellin {W : ℝ → ℂ} (hW : IsMellinTest W) (c : ℝ) :
    Complex.VerticalIntegrable (mellinTransform W) c := by
  have hcompact : HasCompactSupport (fun u => logWeight W (c, u)) :=
    (logSupport_compact hW).of_isClosed_subset (isClosed_tsupport _) (logWeight_support hW c)
  have hsmooth : ContDiff ℝ ∞ (fun u => logWeight W (c, u)) :=
    (logWeight_smooth hW).comp (by fun_prop)
  let f := hcompact.toSchwartzMap (hsmooth)
  let F : SchwartzMap ℝ ℂ := 𝓕 f
  have heq (t : ℝ) : mellinTransform W ((c : ℂ) + (t : ℂ) * Complex.I) =
      F (t / (2 * Real.pi)) := by
    rw [mellin_eq_logWeight_fourier]
    simpa [F, SchwartzMap.fourier_coe] using
      (show 𝓕 (fun u => logWeight W (c, u)) (t / (2 * Real.pi)) =
        𝓕 (f : ℝ → ℂ) (t / (2 * Real.pi)) from rfl)
  unfold Complex.VerticalIntegrable
  simp_rw [heq, div_eq_mul_inv]
  exact F.integrable.comp_mul_right' (inv_ne_zero twoPi_pos.ne')

theorem mellinInversion : mellinInversionStatement := by
  intro W hW c
  refine ⟨verticalIntegrable_mellin hW c, ?_⟩
  intro v hv
  exact mellinInv_mellin_eq c W hv (mellinConvergent W hW c)
    (verticalIntegrable_mellin hW c) hW.1.continuous.continuousAt

/-- Differentiate in the logarithmic variable while keeping the strip parameter free. -/
private def logDerivative (W : ℝ → ℂ) : ℕ → (ℝ × ℝ → ℂ)
  | 0 => logWeight W
  | n + 1 => fun p => fderiv ℝ (logDerivative W n) p (0, 1)

private theorem logDerivative_smooth {W : ℝ → ℂ} (hW : IsMellinTest W) (n : ℕ) :
    ContDiff ℝ ∞ (logDerivative W n) := by
  induction n with
  | zero => exact logWeight_smooth hW
  | succ n ih =>
    exact (ih.contDiff_fderiv_apply (m := ∞) (by simp)).comp
      (show ContDiff ℝ ∞ (fun p : ℝ × ℝ => (p, ((0, 1) : ℝ × ℝ))) by fun_prop)

private theorem logDerivative_eq {W : ℝ → ℂ} (hW : IsMellinTest W) (n : ℕ) (c : ℝ) :
    (fun u => logDerivative W n (c, u)) =
      iteratedDeriv n (fun u => logWeight W (c, u)) := by
  induction n with
  | zero => simp [logDerivative]
  | succ n ih =>
    rw [iteratedDeriv_succ, ← ih]
    ext u
    have hpair : HasDerivAt (fun t : ℝ => (c, t)) (0, 1) u :=
      (hasDerivAt_const u c).prodMk (hasDerivAt_id u)
    exact (((logDerivative_smooth hW n).differentiable (by simp) _
      ).hasFDerivAt.comp_hasDerivAt u hpair).deriv.symm

private theorem logDerivative_support {W : ℝ → ℂ} (hW : IsMellinTest W) (n : ℕ) (c : ℝ) :
    tsupport (fun u => logDerivative W n (c, u)) ⊆ logSupport W := by
  rw [logDerivative_eq hW]
  induction n with
  | zero => simpa using logWeight_support hW c
  | succ n ih =>
    rw [iteratedDeriv_succ]
    exact tsupport_deriv_subset.trans ih

private theorem logDerivative_integrable {W : ℝ → ℂ} (hW : IsMellinTest W) (n : ℕ) (c : ℝ) :
    Integrable (fun u => logDerivative W n (c, u)) := by
  have hc := ((logDerivative_smooth hW n).comp
    (show ContDiff ℝ ∞ (fun u : ℝ => (c, u)) by fun_prop)).continuous
  exact hc.integrable_of_hasCompactSupport
    ((logSupport_compact hW).of_isClosed_subset (isClosed_tsupport _) (logDerivative_support hW n c))

private theorem logDerivative_integral_bound {W : ℝ → ℂ} (hW : IsMellinTest W)
    (a b : ℝ) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ c ∈ Icc a b, (∫ u : ℝ, ‖logDerivative W n (c, u)‖) ≤ C := by
  have hc := (logDerivative_smooth hW n).continuous.norm
  obtain ⟨M, hM⟩ := ((isCompact_Icc (a := a) (b := b)).prod (logSupport_compact hW)).bddAbove_image hc.continuousOn
  refine ⟨(volume (logSupport W)).toReal * max 0 M, by positivity, ?_⟩
  intro c hcab
  have hs : Function.support (fun u => ‖logDerivative W n (c, u)‖) ⊆ logSupport W := by
    intro u hu
    apply logDerivative_support hW n c
    apply subset_tsupport
    exact fun hz => hu (norm_eq_zero.mpr hz)
  have heq : (∫ u : ℝ in logSupport W, ‖logDerivative W n (c, u)‖) =
      ∫ u : ℝ, ‖logDerivative W n (c, u)‖ := by
    symm
    calc
      _ = ∫ u : ℝ in (univ : Set ℝ), ‖logDerivative W n (c, u)‖ := setIntegral_univ.symm
      _ = _ := setIntegral_eq_of_subset_of_forall_sdiff_eq_zero MeasurableSet.univ
        (subset_univ (logSupport W)) fun u hu => Function.notMem_support.mp (fun h => hu.2 (hs h))
  rw [← heq]
  have : IsFiniteMeasure (volume.restrict (logSupport W)) :=
    ⟨by simpa using (logSupport_compact hW).measure_lt_top (μ := volume)⟩
  calc
    _ ≤ ∫ _ : ℝ in logSupport W, max 0 M := by
      apply setIntegral_mono_on (logDerivative_integrable hW n c).norm.integrableOn
        (integrable_const _) (logSupport_compact hW).isClosed.measurableSet
      intro u hu
      exact (hM (mem_image_of_mem _ ⟨hcab, hu⟩)).trans (le_max_right _ _)
    _ = _ := by simp [Measure.real, smul_eq_mul]

theorem mellinRapidDecay : mellinRapidDecayStatement := by
  intro W hW a b N
  obtain ⟨C₀, hC₀, h₀⟩ := logDerivative_integral_bound hW a b 0
  obtain ⟨CN, hCN, hN⟩ := logDerivative_integral_bound hW a b N
  let D : ℝ := C₀ + ((2 * Real.pi) ^ N)⁻¹ * CN
  refine ⟨(2 * max 1 (2 * Real.pi)) ^ N * D, by dsimp [D]; positivity, ?_⟩
  intro s ha hb
  let u := s.im / (2 * Real.pi)
  let f := fun u => logWeight W (s.re, u)
  have hf : ContDiff ℝ ∞ f := (logWeight_smooth hW).comp (by fun_prop)
  have hbound : (1 + |u| ^ N) * ‖mellinTransform W s‖ ≤ D := by
    rw [mellin_eq_logWeight_fourier]
    change (1 + |u| ^ N) * ‖𝓕 f u‖ ≤ D
    refine (Real.one_add_pow_mul_norm_fourier_le (hf.of_le (by simp)) (fun k _ => ?_) u).trans ?_
    · rw [show f = _ from rfl, ← logDerivative_eq hW k s.re]
      exact logDerivative_integrable hW k s.re
    · rw [show f = _ from rfl, ← logDerivative_eq hW N s.re]
      exact add_le_add (h₀ _ ⟨ha, hb⟩)
        (mul_le_mul_of_nonneg_left (hN _ ⟨ha, hb⟩) (by positivity))
  have hu : |s.im| = (2 * Real.pi) * |u| := by
    simp [u, abs_div, abs_of_pos twoPi_pos, mul_div_cancel₀ _ twoPi_pos.ne']
  have hbase : 1 + |s.im| ≤ (2 * max 1 (2 * Real.pi)) * max 1 |u| := by
    rw [hu]
    have h1 : 1 ≤ max 1 (2 * Real.pi) * max 1 |u| := by
      simpa using mul_le_mul (le_max_left (1 : ℝ) _) (le_max_left (1 : ℝ) _)
        zero_le_one (by positivity)
    have h2 : (2 * Real.pi) * |u| ≤ max 1 (2 * Real.pi) * max 1 |u| :=
      mul_le_mul (le_max_right _ _) (le_max_right _ _) (abs_nonneg _) (by positivity)
    linarith
  have hpow : (max 1 |u|) ^ N ≤ 1 + |u| ^ N := by
    rcases le_total |u| 1 with h | h
    · rw [max_eq_left h, one_pow]; linarith [pow_nonneg (abs_nonneg u) N]
    · rw [max_eq_right h]; linarith
  apply (le_div_iff₀ (by positivity)).2
  calc
    _ ≤ ‖mellinTransform W s‖ * ((2 * max 1 (2 * Real.pi)) * max 1 |u|) ^ N :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hbase _) (norm_nonneg _)
    _ = (2 * max 1 (2 * Real.pi)) ^ N *
        ((max 1 |u|) ^ N * ‖mellinTransform W s‖) := by rw [mul_pow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right hpow
      (norm_nonneg _)).trans hbound) (by positivity)

private theorem mellinKernel_norm (v c t : ℝ) (hv : 0 < v) :
    ‖(v : ℂ) ^ (-((c : ℂ) + (t : ℂ) * Complex.I))‖ = v ^ (-c) := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hv]
  simp

theorem mellinTruncation : mellinTruncationStatement := by
  intro W hW c A hA
  obtain ⟨N, hN⟩ := exists_nat_ge A
  obtain ⟨B, hB, hdecay⟩ := mellinRapidDecay W hW c c (N + 2)
  let J : ℝ → ℝ := fun t => (1 + t ^ 2)⁻¹
  have hJ : Integrable J := integrable_inv_one_add_sq
  have hJ_nonneg (t : ℝ) : 0 ≤ J t := by dsimp [J]; positivity
  let K : ℝ := ∫ t, J t
  have hK : 0 ≤ K := integral_nonneg hJ_nonneg
  refine ⟨(1 / (2 * Real.pi)) * (B * K), by positivity, ?_⟩
  intro Y v hY hv
  let f : ℝ → ℂ := fun t =>
    (v : ℂ) ^ (-((c : ℂ) + (t : ℂ) * Complex.I)) *
      mellinTransform W ((c : ℂ) + (t : ℂ) * Complex.I)
  have hf_norm (t : ℝ) : ‖f t‖ =
      v ^ (-c) * ‖mellinTransform W ((c : ℂ) + (t : ℂ) * Complex.I)‖ := by
    simp only [f, norm_mul, mellinKernel_norm v c t hv]
  have hVert := verticalIntegrable_mellin hW c
  have hkernel : Continuous (fun t : ℝ =>
      (v : ℂ) ^ (-((c : ℂ) + (t : ℂ) * Complex.I))) := by
    simp_rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hv.ne')]
    fun_prop
  have hf : Integrable f := by
    apply ((hVert.norm.const_mul (v ^ (-c))).mono
      (hkernel.aestronglyMeasurable.mul hVert.aestronglyMeasurable))
    filter_upwards with t
    change ‖f t‖ ≤ ‖v ^ (-c) * ‖mellinTransform W ((c : ℂ) + (t : ℂ) * Complex.I)‖‖
    rw [hf_norm, Real.norm_of_nonneg (by positivity)]
  have hInv := (mellinInversion W hW c).2 v hv
  change (1 / (2 * Real.pi) : ℝ) • (∫ t, f t) = W v at hInv
  rw [← hInv]
  change ‖(1 / (2 * Real.pi) : ℝ) • (∫ t, f t) -
    (1 / (2 * Real.pi) : ℝ) • (∫ t in Icc (-Y) Y, f t)‖ ≤ _
  rw [← smul_sub, ← setIntegral_compl isCompact_Icc.measurableSet hf, norm_smul,
    Real.norm_of_nonneg (by positivity : 0 ≤ 1 / (2 * Real.pi))]
  have htail (t : ℝ) (ht : t ∈ (Icc (-Y) Y)ᶜ) :
      ‖f t‖ ≤ (B * Y ^ (-A) * v ^ (-c)) * J t := by
    have htY : Y ≤ |t| := by
      simp only [mem_compl_iff, mem_Icc, not_and_or, not_le] at ht
      rcases ht with ht | ht
      · have := neg_le_abs t
        linarith
      · exact ht.le.trans (le_abs_self t)
    have hbound : ‖mellinTransform W ((c : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        B / (1 + |t|) ^ (N + 2) := by
      simpa using hdecay ((c : ℂ) + (t : ℂ) * Complex.I) (by simp) (by simp)
    have hYpos : 0 < Y := by linarith
    have hpow : Y ^ A ≤ (1 + |t|) ^ N := by
      rw [← Real.rpow_natCast]
      exact (Real.rpow_le_rpow hYpos.le (by linarith) hA).trans
        (Real.rpow_le_rpow_of_exponent_le (by simp) hN)
    have hsq : 1 + t ^ 2 ≤ (1 + |t|) ^ 2 := by
      nlinarith [abs_nonneg t, sq_abs t]
    have hden : Y ^ A * (1 + t ^ 2) ≤ (1 + |t|) ^ (N + 2) := by
      rw [pow_add]
      exact mul_le_mul hpow hsq (by positivity) (by positivity)
    rw [hf_norm]
    calc
      _ ≤ v ^ (-c) * (B / (1 + |t|) ^ (N + 2)) :=
        mul_le_mul_of_nonneg_left hbound (by positivity)
      _ ≤ v ^ (-c) * (B / (Y ^ A * (1 + t ^ 2))) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hB (by positivity) hden)
          (by positivity)
      _ = _ := by
        dsimp [J]
        rw [Real.rpow_neg hYpos.le, div_eq_mul_inv, mul_inv]
        ring
  calc
    _ ≤ (1 / (2 * Real.pi)) * ∫ t in (Icc (-Y) Y)ᶜ, ‖f t‖ :=
      mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (by positivity)
    _ ≤ (1 / (2 * Real.pi)) * ∫ t in (Icc (-Y) Y)ᶜ,
        (B * Y ^ (-A) * v ^ (-c)) * J t := by
      refine mul_le_mul_of_nonneg_left (setIntegral_mono_on hf.norm.integrableOn
        (hJ.const_mul _).integrableOn isCompact_Icc.measurableSet.compl htail) (by positivity)
    _ ≤ (1 / (2 * Real.pi)) * ((B * Y ^ (-A) * v ^ (-c)) * K) := by
      rw [integral_const_mul]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact mul_le_mul_of_nonneg_left
        (setIntegral_le_integral hJ (Filter.Eventually.of_forall hJ_nonneg)) (by positivity)
    _ = _ := by ring

/-- The positive-sign Fourier transform in angular frequency. -/
noncomputable def angularFourier : angularFourierType := GinvSpec.angularFourier

/-- Smooth functions with compact support in the positive reals, extended by zero. -/
def IsMellinTest : isMellinTestType := GinvSpec.IsMellinTest

/-- The Mellin integral over the positive real axis. -/
noncomputable def mellinTransform : mellinTransformType := GinvSpec.mellinTransform

/-- The inverse Mellin integral restricted to imaginary parts in `[-Y, Y]`. -/
noncomputable def truncatedMellin : truncatedMellinType := GinvSpec.truncatedMellin

end

end LocalUniformity.Ginv
