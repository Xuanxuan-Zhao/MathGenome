import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Gshort
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Ginv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

open MeasureTheory Set

namespace LocalUniformity.Gshort

noncomputable section

open GinvSpec GshortSpec

def shortKernel := GshortSpec.shortKernel

private def phase (t s : ℝ) : ℂ :=
  Complex.exp ((t : ℂ) * (Real.log s : ℂ) * Complex.I)

private theorem norm_phase (t s : ℝ) : ‖phase t s‖ = 1 := by
  simp [phase, Complex.norm_exp, Complex.mul_re, Complex.mul_im]

private theorem continuous_phase (w : ℝ) :
    Continuous (fun t : ℝ => Complex.exp ((t : ℂ) * (w : ℂ) * Complex.I)) :=
  ((Complex.continuous_ofReal.mul continuous_const).mul continuous_const).cexp

private theorem continuous_angular {b : ℝ → ℂ} (hb : Integrable b) :
    Continuous (angularFourier b) := by
  unfold angularFourier
  apply continuous_of_dominated (bound := fun t => ‖b t‖)
  · intro w
    exact hb.aestronglyMeasurable.mul (continuous_phase w).aestronglyMeasurable
  · intro w
    filter_upwards with t
    simp [Complex.norm_exp, Complex.mul_re, Complex.mul_im]
  · exact hb.norm
  · filter_upwards with t
    exact continuous_const.mul
      (((continuous_const.mul Complex.continuous_ofReal).mul continuous_const).cexp)

private theorem integrable_of_compact {b : ℝ → ℂ} (hb : HasCompactSupport b)
    (h₂ : MemLp b 2) : Integrable b := by
  apply (integrableOn_iff_integrable_of_support_subset (subset_tsupport b)).1
  have : IsFiniteMeasure (volume.restrict (tsupport b)) :=
    ⟨by simpa using hb.measure_lt_top (μ := volume)⟩
  exact (h₂.restrict (tsupport b)).integrable (by norm_num)

private theorem kernel_endpoint {z h : ℝ} (hz : 0 < z) (hh : 0 ≤ h) (t : ℝ) :
    (1 + (t : ℂ) * Complex.I) * shortKernel z h t =
      (z + h : ℝ) • phase t (z + h) - z • phase t z := by
  have he (s : ℝ) (hs : 0 < s) : (s : ℂ) ^ ((t : ℂ) * Complex.I) = phase t s := by
    rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hs.ne'), ← Complex.ofReal_log hs.le, phase]
    congr 1
    ring
  have h₁ (s : ℝ) (hs : 0 < s) :
      (s : ℂ) ^ ((t : ℂ) * Complex.I + 1) = s • phase t s := by
    rw [Complex.cpow_add _ _ (by exact_mod_cast hs.ne'), Complex.cpow_one, he _ hs,
      Complex.real_smul, mul_comm]
  have hn : 1 + (t : ℂ) * Complex.I ≠ 0 := by
    intro H
    have := congrArg Complex.re H
    simp [Complex.mul_re] at this
  unfold shortKernel GshortSpec.shortKernel
  calc
    _ = (1 + (t : ℂ) * Complex.I) *
        (∫ s in z..z + h, (s : ℂ) ^ ((t : ℂ) * Complex.I)) := by
      congr 1
      apply intervalIntegral.integral_congr
      intro s hs
      rw [uIcc_of_le (by linarith)] at hs
      exact (he s (hz.trans_le hs.1)).symm
    _ = _ := by
      rw [integral_cpow (Or.inl (by simp [Complex.mul_re])), h₁ _ (by linarith),
        h₁ _ hz, add_comm ((t : ℂ) * Complex.I) 1]
      field_simp

private theorem integrable_phase_mul {b : ℝ → ℂ} (hb : Integrable b) (s : ℝ) :
    Integrable (fun t => b t * phase t s) := by
  refine hb.norm.mono' (hb.aestronglyMeasurable.mul
    (continuous_phase (Real.log s)).aestronglyMeasurable) ?_
  filter_upwards with t
  simp [norm_phase]

private theorem integrable_phase_prod {b : ℝ → ℂ} (hb : Integrable b) (z h : ℝ) :
    Integrable (fun p : ℝ × ℝ => b p.1 * phase p.1 p.2)
      (volume.prod (volume.restrict (Ioc z (z + h)))) := by
  let ν : Measure ℝ := volume.restrict (Ioc z (z + h))
  let f : ℝ × ℝ → ℂ := fun p => b p.1 * phase p.1 p.2
  have he : AEStronglyMeasurable f (volume.prod ν) := by
    apply hb.aestronglyMeasurable.comp_fst.mul
    apply Measurable.aestronglyMeasurable
    exact ((Complex.continuous_ofReal.measurable.comp measurable_fst).mul
      (Complex.continuous_ofReal.measurable.comp (Real.measurable_log.comp measurable_snd))
      |>.mul measurable_const).cexp
  change Integrable f (volume.prod ν)
  refine (integrable_prod_iff he).2 ⟨?_, ?_⟩
  · refine Filter.Eventually.of_forall fun t => ?_
    have hp : Measurable (phase t) := by
      unfold phase
      exact ((measurable_const.mul (Complex.continuous_ofReal.measurable.comp
        Real.measurable_log)).mul measurable_const).cexp
    have hm : AEStronglyMeasurable (fun s => b t * phase t s) ν :=
      ((measurable_const : Measurable (fun _ : ℝ => b t)).mul hp).aestronglyMeasurable
    exact (integrable_const ‖b t‖).mono' hm
      (Filter.Eventually.of_forall fun s => by simp [f, norm_phase])
  · simp only [f, norm_mul, norm_phase, mul_one, integral_const]
    exact hb.norm.const_mul _

private theorem angular_short {b : ℝ → ℂ} (hb : Integrable b) {z h : ℝ} (hh : 0 ≤ h) :
    (∫ t, b t * shortKernel z h t) =
      ∫ s in z..z + h, angularFourier b (Real.log s) := by
  simp only [shortKernel, GshortSpec.shortKernel, intervalIntegral.integral_of_le
    (show z ≤ z + h by linarith)]
  simp_rw [← integral_const_mul]
  exact integral_integral_swap (f := fun t s => b t * phase t s) (integrable_phase_prod hb z h)

private theorem integral_support_bound {f : ℝ → ℝ} (hf : Integrable f) (hf₀ : ∀ t, 0 ≤ f t)
    {s s' : Set ℝ} (hsub : s ⊆ s') :
    (∫ t in s, f t) ≤ ∫ t in s', f t :=
  setIntegral_mono_set hf.integrableOn (Filter.Eventually.of_forall hf₀)
    (Filter.Eventually.of_forall hsub)

/-- Bound the weighted energy by a finite sum over dyadic annuli. -/
private theorem weighted_frequency_bound {f : ℝ → ℝ} (hf : Integrable f) (hf₀ : ∀ t, 0 ≤ f t)
    (hfc : HasCompactSupport f) {T U V : ℝ} (hT : 0 < T) (hU : 0 ≤ U) (hV : 0 ≤ V)
    (hg : ∀ R : ℝ, T ≤ R → (∫ t in Icc (-R) R, f t) ≤ U + R * V) :
    (∫ t, f t / (T ^ 2 + t ^ 2)) ≤ 5 * ((U + T * V) / T ^ 2) := by
  let A := fun R : ℝ => Icc (-R) R
  let g := fun t => f t / (T ^ 2 + t ^ 2)
  have hg₀ (t : ℝ) : 0 ≤ g t := div_nonneg (hf₀ t) (by positivity)
  have hdom (R : ℝ) (hR : 0 < R) (t : ℝ) (ht : R ^ 2 ≤ T ^ 2 + t ^ 2) :
      g t ≤ (R ^ 2)⁻¹ * f t := by
    rw [mul_comm, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left (hf₀ t) (by positivity) ht
  have hgi : Integrable g := by
    refine (hf.const_mul (T ^ 2)⁻¹).mono' (hf.aestronglyMeasurable.div₀
      (((continuous_const.add (continuous_id.pow 2)) : Continuous (fun t : ℝ =>
        T ^ 2 + t ^ 2))).aestronglyMeasurable) ?_
    filter_upwards with t
    rw [Real.norm_of_nonneg (hg₀ t)]
    exact hdom T hT t (by nlinarith)
  have hmono (R S : ℝ) (h : R ≤ S) : A R ⊆ A S :=
    Icc_subset_Icc (neg_le_neg h) h
  have hshell (R : ℝ) (hR : T ≤ R) :
      (∫ t in A (2 * R) \ A R, g t) ≤ (U + (2 * R) * V) / R ^ 2 := by
    have hpos := hT.trans_le hR
    have hm : MeasurableSet (A (2 * R) \ A R) := measurableSet_Icc.diff measurableSet_Icc
    calc
      _ ≤ ∫ t in A (2 * R) \ A R, (R ^ 2)⁻¹ * f t := by
        refine setIntegral_mono_on hgi.integrableOn (hf.const_mul _).integrableOn hm ?_
        intro t ht
        apply hdom R hpos
        have ht' : ¬ |t| ≤ R := by
          simpa only [A, Set.mem_Icc, abs_le] using ht.2
        have hsq : R ^ 2 ≤ t ^ 2 := by
          rw [← sq_abs t]
          exact pow_le_pow_left₀ hpos.le (le_of_lt (lt_of_not_ge ht')) 2
        nlinarith
      _ ≤ _ := by
        rw [integral_const_mul]
        have hsub := integral_support_bound hf hf₀
          (sdiff_subset : A (2 * R) \ A R ⊆ A (2 * R))
        rw [div_eq_mul_inv, mul_comm (U + _)]
        exact mul_le_mul_of_nonneg_left (hsub.trans (hg _ (by linarith))) (by positivity)
  have hann (n : ℕ) (R : ℝ) (hR : T ≤ R) :
      (∫ t in A (2 ^ n * R) \ A R, g t) ≤ 4 * ((U + R * V) / R ^ 2) := by
    have hpos := hT.trans_le hR
    induction n generalizing R with
    | zero =>
        simp only [pow_zero, one_mul, sdiff_self, setIntegral_empty]
        positivity
    | succ n ih =>
        have hR₂ : T ≤ 2 * R := by linarith
        have houter : 2 * R ≤ 2 ^ n * (2 * R) := by
          simpa using mul_le_mul_of_nonneg_right
            (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := n)) (show 0 ≤ 2 * R by positivity)
        have heq : 2 ^ (n + 1) * R = 2 ^ n * (2 * R) := by rw [pow_succ, mul_assoc]
        have hset : (A (2 * R) \ A R) ∪ (A (2 ^ n * (2 * R)) \ A (2 * R)) =
            A (2 ^ n * (2 * R)) \ A R := by
          have h₁ := hmono _ _ (show R ≤ 2 * R by linarith)
          have h₂ := hmono _ _ houter
          ext t
          simp only [mem_union, mem_sdiff]
          grind
        have hd : Disjoint (A (2 * R) \ A R) (A (2 ^ n * (2 * R)) \ A (2 * R)) :=
          disjoint_left.mpr fun _ hx hy => hy.2 hx.1
        rw [heq, ← hset, setIntegral_union hd (measurableSet_Icc.diff measurableSet_Icc)
          hgi.integrableOn hgi.integrableOn]
        refine (add_le_add (hshell R hR) (ih (2 * R) hR₂ (by positivity))).trans ?_
        field_simp
        nlinarith [mul_nonneg hpos.le hV]
  obtain ⟨M, hM⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℝ)).mp hfc.isBounded
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (M / T) (by norm_num : (1 : ℝ) < 2)
  have hinside : Function.support g ⊆ A (2 ^ n * T) := by
    intro t ht
    have htf : t ∈ Function.support f := by
      simpa [Function.mem_support, g] using (show f t ≠ 0 from fun he =>
        ht (by simp [g, he]))
    have htm := hM (subset_tsupport _ htf)
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at htm
    exact (abs_le.mp (htm.trans (le_of_lt ((div_lt_iff₀ hT).mp hn))))
  have hsmall : A T ⊆ A (2 ^ n * T) := hmono _ _ (by
    simpa using mul_le_mul_of_nonneg_right
      (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := n)) hT.le)
  have hbase : (∫ t in A T, g t) ≤ (U + T * V) / T ^ 2 := by
    calc
      _ ≤ ∫ t in A T, (T ^ 2)⁻¹ * f t :=
        setIntegral_mono_on hgi.integrableOn (hf.const_mul _).integrableOn measurableSet_Icc
          (fun t _ => hdom _ hT t (by nlinarith))
      _ ≤ _ := by
        rw [integral_const_mul, div_eq_mul_inv, mul_comm (U + _)]
        exact mul_le_mul_of_nonneg_left (hg T le_rfl) (by positivity)
  change (∫ t, g t) ≤ _
  have he : (∫ t in A (2 ^ n * T), g t) = ∫ t, g t := by
    calc
      _ = ∫ t in (univ : Set ℝ), g t := by
        symm
        exact setIntegral_eq_of_subset_of_forall_sdiff_eq_zero MeasurableSet.univ
          (subset_univ _) (fun t ht => Function.notMem_support.mp (fun hg' => ht.2 (hinside hg')))
      _ = _ := setIntegral_univ
  rw [← he, ← sdiff_union_of_subset hsmall, setIntegral_union disjoint_sdiff_left measurableSet_Icc
      hgi.integrableOn hgi.integrableOn]
  linarith [hann n T le_rfl]

private theorem interval_energy_le {F : ℝ → ℂ} (hF : Continuous F)
    {z h : ℝ} (hh : 0 < h) :
    ‖∫ s in z..z + h, F s‖ ^ 2 ≤ h * ∫ s in z..z + h, ‖F s‖ ^ 2 := by
  let A := ∫ s in z..z + h, ‖F s‖
  let m := A / h
  have hzh : z ≤ z + h := by linarith
  have hA : 0 ≤ A := intervalIntegral.integral_nonneg_of_forall hzh fun s => norm_nonneg _
  have hm : m * h = A := div_mul_cancel₀ A hh.ne'
  have hv : 0 ≤ ∫ s in z..z + h, (‖F s‖ - m) ^ 2 :=
    intervalIntegral.integral_nonneg_of_forall hzh fun s => sq_nonneg _
  have he : (∫ s in z..z + h, (‖F s‖ - m) ^ 2) =
      (∫ s in z..z + h, ‖F s‖ ^ 2) - (2 * m) * A + h * m ^ 2 := by
    have hp (s : ℝ) : (‖F s‖ - m) ^ 2 =
        ‖F s‖ ^ 2 - (2 * m) * ‖F s‖ + m ^ 2 := by ring
    simp_rw [hp]
    have h₁ : IntervalIntegrable (fun s => ‖F s‖ ^ 2) volume z (z + h) :=
      (hF.norm.pow 2).intervalIntegrable _ _
    have h₂ : IntervalIntegrable (fun s => (2 * m) * ‖F s‖) volume z (z + h) :=
      (continuous_const.mul hF.norm).intervalIntegrable _ _
    have h₃ : IntervalIntegrable (fun _ => m ^ 2) volume z (z + h) :=
      continuous_const.intervalIntegrable _ _
    simp only [intervalIntegral.integral_add (h₁.sub h₂) h₃, intervalIntegral.integral_sub h₁ h₂,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]
    congr 1
    ring
  have hhA : A ^ 2 ≤ h * ∫ s in z..z + h, ‖F s‖ ^ 2 := by
    rw [he] at hv
    have hv' := mul_nonneg hh.le hv
    nlinarith [congrArg (fun x : ℝ => x * m * h) hm, congrArg (fun x : ℝ => x * A) hm]
  exact (pow_le_pow_left₀ (norm_nonneg _) (intervalIntegral.norm_integral_le_integral_norm hzh) 2).trans hhA

private theorem continuous_interval_translate {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → E} (hf : Continuous f) (a b : ℝ) :
    Continuous (fun z => ∫ s in a + z..b + z, f s) := by
  simp_rw [← intervalIntegral.integral_comp_add_right (a := a) (b := b) f]
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun z t => f (t + z)) (hf.comp (continuous_snd.add continuous_fst)) a b

private theorem continuous_short_integral {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → E} (hf : Continuous f) (h : ℝ) :
    Continuous (fun z => ∫ s in z..z + h, f s) := by
  simpa only [zero_add, add_comm h] using continuous_interval_translate hf 0 h

private theorem interval_energy_average {F : ℝ → ℂ} (hF : Continuous F)
    {L R h : ℝ} (hLR : L ≤ R) (hh : 0 < h) :
    (∫ z in L..R, ‖∫ s in z..z + h, F s‖ ^ 2) ≤
      h ^ 2 * ∫ s in L..R + h, ‖F s‖ ^ 2 := by
  let g := fun s => ‖F s‖ ^ 2
  have hg : Continuous g := hF.norm.pow 2
  have hJ := continuous_short_integral hF h
  have hJg := continuous_short_integral hg h
  have hprod : Integrable (Function.uncurry fun (z u : ℝ) => g (u + z))
      ((volume.restrict (Icc L R)).prod (volume.restrict (Icc 0 h))) := by
    rw [Measure.prod_restrict]
    exact (hg.comp (continuous_snd.add continuous_fst)).continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)
  calc
    _ ≤ ∫ z in L..R, h * (∫ s in z..z + h, g s) := by
      apply intervalIntegral.integral_mono_on hLR ((hJ.norm.pow 2).intervalIntegrable _ _)
        ((continuous_const.mul hJg).intervalIntegrable _ _)
      intro z _
      exact interval_energy_le hF hh
    _ = h * (∫ u in 0..h, ∫ s in L + u..R + u, g s) := by
      rw [intervalIntegral.integral_const_mul]
      congr 1
      have hs (z : ℝ) : (∫ u in 0..h, g (u + z)) = ∫ s in z..z + h, g s := by
        simpa only [zero_add, add_comm h] using
          (intervalIntegral.integral_comp_add_right (a := 0) (b := h) g z)
      simp_rw [← hs, ← intervalIntegral.integral_comp_add_right (a := L) (b := R) g]
      simp_rw [intervalIntegral.integral_of_le hLR, intervalIntegral.integral_of_le hh.le,
        ← integral_Icc_eq_integral_Ioc]
      refine (integral_integral_swap hprod).trans ?_
      apply integral_congr_ae
      filter_upwards with u
      apply integral_congr_ae
      filter_upwards with z
      rw [add_comm u z]
    _ ≤ h * (∫ _ in 0..h, (∫ s in L..R + h, g s)) := by
      apply mul_le_mul_of_nonneg_left _ hh.le
      have hcont := continuous_interval_translate hg L R
      refine intervalIntegral.integral_mono_on hh.le (hcont.intervalIntegrable _ _)
        (continuous_const.intervalIntegrable _ _) ?_
      intro u hu
      exact intervalIntegral.integral_mono_interval (by linarith [hu.1])
        (add_le_add hLR le_rfl) (by linarith [hu.2])
        (Filter.Eventually.of_forall fun _ => sq_nonneg _) (hg.intervalIntegrable _ _)
    _ = _ := by rw [intervalIntegral.integral_const]; simp [smul_eq_mul]; ring

private theorem log_energy_le {B : ℝ → ℂ} (hB : Integrable (fun w => ‖B w‖ ^ 2))
    {L M : ℝ} (hL : 0 < L) (hLM : L ≤ M) :
    (∫ s in L..M, ‖B (Real.log s)‖ ^ 2) ≤ M * (∫ w, ‖B w‖ ^ 2) := by
  let A := Icc (Real.log L) (Real.log M)
  have hM : 0 < M := hL.trans_le hLM
  have him : Real.exp '' A = Icc L M := by
    simp [A, Real.image_exp_Icc, Real.exp_log hL, Real.exp_log hM]
  rw [intervalIntegral.integral_of_le hLM, ← integral_Icc_eq_integral_Ioc, ← him,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Icc
      (fun w _ => (Real.hasDerivAt_exp w).hasDerivWithinAt) Real.exp_injective.injOn]
  simp_rw [Real.log_exp]
  have hweight : IntegrableOn (fun w => |Real.exp w| • ‖B w‖ ^ 2) A := by
    refine (hB.const_mul M).integrableOn.mono' ?_ ?_
    · exact (Real.continuous_exp.abs.aestronglyMeasurable.smul
        hB.aestronglyMeasurable.restrict)
    · refine (ae_restrict_iff' measurableSet_Icc).2 (Filter.Eventually.of_forall fun w hw => ?_)
      have hw' := Real.exp_le_exp.mpr hw.2
      rw [Real.exp_log hM] at hw'
      simpa [smul_eq_mul, abs_of_pos (Real.exp_pos w), Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg (Real.exp_pos w).le (sq_nonneg ‖B w‖))] using
        mul_le_mul_of_nonneg_right hw' (sq_nonneg ‖B w‖)
  calc
    _ ≤ ∫ w in A, M * ‖B w‖ ^ 2 := by
      refine setIntegral_mono_on hweight (hB.const_mul M).integrableOn measurableSet_Icc ?_
      intro w hw
      have hw' := Real.exp_le_exp.mpr hw.2
      rw [Real.exp_log hM] at hw'
      simpa [Real.log_exp, smul_eq_mul, abs_of_pos (Real.exp_pos w)] using
        mul_le_mul_of_nonneg_right hw' (sq_nonneg ‖B w‖)
    _ = M * ∫ w in A, ‖B w‖ ^ 2 := integral_const_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (setIntegral_le_integral hB (Filter.Eventually.of_forall fun _ => sq_nonneg _)) hM.le

private def frequencyFactor (T t : ℝ) : ℂ :=
  (T : ℂ) + (t : ℂ) * Complex.I

private theorem frequencyFactor_sq (T t : ℝ) :
    ‖frequencyFactor T t‖ ^ 2 = T ^ 2 + t ^ 2 := by
  rw [Complex.sq_norm]
  simp [frequencyFactor, Complex.normSq_apply, Complex.mul_re, Complex.mul_im, pow_two]

private theorem frequencyFactor_ne {T : ℝ} (hT : 0 < T) (t : ℝ) :
    frequencyFactor T t ≠ 0 := by
  intro H
  have H' := congrArg Complex.re H
  exact hT.ne' (by simpa [frequencyFactor, Complex.mul_re] using H')

/-- Express the kernel integral through one regularized Fourier transform. -/
private theorem kernel_regularized {b : ℝ → ℂ} {T z h : ℝ}
    (hT : 0 < T) (hz : 0 < z) (hh : 0 ≤ h)
    (hq : Integrable (fun t => b t / frequencyFactor T t)) :
    (∫ t, b t * shortKernel z h t) =
      (T - 1) • (∫ s in z..z + h, angularFourier (fun t => b t / frequencyFactor T t) (Real.log s)) +
      (z + h) • angularFourier (fun t => b t / frequencyFactor T t) (Real.log (z + h)) -
      z • angularFourier (fun t => b t / frequencyFactor T t) (Real.log z) := by
  let q := fun t => b t / frequencyFactor T t
  have hf (t : ℝ) : b t * shortKernel z h t =
      (T - 1) • (q t * shortKernel z h t) +
        (z + h) • (q t * phase t (z + h)) - z • (q t * phase t z) := by
    have hq' : q t * frequencyFactor T t = b t := div_mul_cancel₀ _ (frequencyFactor_ne hT t)
    calc
      _ = q t * (frequencyFactor T t * shortKernel z h t) := by rw [← mul_assoc, hq']
      _ = q t * ((T - 1) • shortKernel z h t +
          (1 + (t : ℂ) * Complex.I) * shortKernel z h t) := by
        simp only [frequencyFactor, Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one]
        ring
      _ = _ := by
        rw [kernel_endpoint hz hh t]
        simp only [Complex.real_smul]
        ring
  have hi : Integrable (fun t => q t * shortKernel z h t) := by
    let ν : Measure ℝ := volume.restrict (Ioc z (z + h))
    have he : (fun t => q t * shortKernel z h t) = fun t => ∫ s, q t * phase t s ∂ν := by
      ext t
      rw [shortKernel, GshortSpec.shortKernel, intervalIntegral.integral_of_le (by linarith),
        integral_const_mul]
      rfl
    rw [he]
    exact (integrable_phase_prod hq z h).integral_prod_left
  have hleft : Integrable (fun t => z • (q t * phase t z)) :=
    (integrable_phase_mul hq z).smul z
  have hright : Integrable (fun t => (z + h) • (q t * phase t (z + h))) :=
    (integrable_phase_mul hq (z + h)).smul (z + h)
  have hshort : Integrable (fun t => (T - 1) • (q t * shortKernel z h t)) := hi.smul (T - 1)
  let f₁ := fun t => (T - 1) • (q t * shortKernel z h t)
  let f₂ := fun t => (z + h) • (q t * phase t (z + h))
  let f₃ := fun t => z • (q t * phase t z)
  calc
    _ = ∫ t, (f₁ + f₂) t - f₃ t := integral_congr_ae (Filter.Eventually.of_forall hf)
    _ = (∫ t, (f₁ + f₂) t) - ∫ t, f₃ t := integral_sub (hshort.add hright) hleft
    _ = ((∫ t, f₁ t) + ∫ t, f₂ t) - ∫ t, f₃ t := by
      exact congrArg (fun w : ℂ => w - ∫ t, f₃ t)
        (integral_add' (show Integrable f₁ from hshort) (show Integrable f₂ from hright))
    _ = _ := by
      simp only [f₁, f₂, f₃, integral_smul, angular_short (show Integrable q from hq) hh]
      rfl

private theorem norm_add_sub_sq (x y z : ℂ) :
    ‖x + y - z‖ ^ 2 ≤ 3 * (‖x‖ ^ 2 + ‖y‖ ^ 2 + ‖z‖ ^ 2) := by
  have hle := (norm_sub_le (x + y) z).trans (add_le_add (norm_add_le x y) (le_refl ‖z‖))
  refine (pow_le_pow_left₀ (norm_nonneg _) hle 2).trans ?_
  nlinarith [sq_nonneg (‖x‖ - ‖y‖), sq_nonneg (‖x‖ - ‖z‖), sq_nonneg (‖y‖ - ‖z‖)]

set_option maxHeartbeats 800000 in
theorem shortEnergyOn : shortEnergyOnStatement := by
  intro a d ha had
  have hd := ha.trans_le had
  refine ⟨30 * Real.pi * (d + 1) * (1 + 2 * (d + 1) ^ 2), by positivity, ?_⟩
  intro X h U V b hh hX hU hV hb hb₂ hg
  have hh₀ : 0 < h := by linarith
  have hX₀ : 0 < X := hh₀.trans_le hX
  let T := X / h
  have hT : 0 < T := div_pos hX₀ hh₀
  have hT₁ : 1 ≤ T := (one_le_div₀ hh₀).2 hX
  have hTh : T * h = X := div_mul_cancel₀ _ hh₀.ne'
  let q := fun t => b t / frequencyFactor T t
  have hq₂ : MemLp q 2 := by
    have hc : Continuous (frequencyFactor T) :=
      continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
    refine hb₂.of_le (hb₂.aestronglyMeasurable.div₀ hc.aestronglyMeasurable) ?_
    filter_upwards with t
    have hnorm : 1 ≤ ‖frequencyFactor T t‖ := by
      by_contra! H
      have H' := pow_lt_pow_left₀ H (norm_nonneg _) (by decide : 2 ≠ 0)
      rw [frequencyFactor_sq] at H'
      nlinarith [mul_nonneg (sub_nonneg.mpr hT₁) (show 0 ≤ T + 1 by positivity)]
    exact (norm_div (b t) (frequencyFactor T t)).trans_le (div_le_self (norm_nonneg (b t)) hnorm)
  have hqc : HasCompactSupport q :=
    hb.mono (fun t ht ht' => ht (by simp [q, ht']))
  have hq₁ := integrable_of_compact hqc hq₂
  have hfreq : (∫ t, ‖q t‖ ^ 2) ≤ 5 * ((U + T * V) / T ^ 2) := by
    simp_rw [q, norm_div, div_pow, frequencyFactor_sq]
    exact weighted_frequency_bound ((memLp_two_iff_integrable_sq_norm hb₂.aestronglyMeasurable).1 hb₂)
      (fun _ => sq_nonneg _) (hb.mono (fun t ht ht' => ht (by simp [ht']))) hT hU hV hg
  let B := angularFourier q
  have hB := continuous_angular hq₁
  obtain ⟨hB₂, hBE⟩ := Ginv.plancherel q hqc hq₂
  let L := a * X
  let R := d * X
  let M := R + h
  have hL : 0 < L := mul_pos ha hX₀
  have hLR : L ≤ R := mul_le_mul_of_nonneg_right had hX₀.le
  have hLM : L ≤ M := hLR.trans (by dsimp [M]; linarith)
  have hM : 0 < M := hL.trans_le hLM
  have hMmax : M ≤ (d + 1) * X := by dsimp [M, R]; linarith
  let F := fun s => B (Real.log (max L s))
  have hF : Continuous F := by
    apply hB.comp
    exact (continuous_const.max continuous_id).log (fun s =>
      (hL.trans_le (le_max_left L s)).ne')
  have hFid (s : ℝ) (hs : L ≤ s) : F s = B (Real.log s) := by simp [F, max_eq_right hs]
  let E := ∫ s in L..M, ‖F s‖ ^ 2
  have hE₀ : 0 ≤ E := intervalIntegral.integral_nonneg_of_forall hLM fun _ => sq_nonneg _
  have hE : E ≤ M * (2 * Real.pi * (5 * ((U + T * V) / T ^ 2))) := by
    dsimp only [E]
    have he : (∫ s in L..M, ‖F s‖ ^ 2) = ∫ s in L..M, ‖B (Real.log s)‖ ^ 2 := by
      apply intervalIntegral.integral_congr
      intro s hs
      rw [uIcc_of_le hLM] at hs
      simp only [hFid s hs.1]
    rw [he]
    refine (log_energy_le ((memLp_two_iff_integrable_sq_norm hB₂.aestronglyMeasurable).1 hB₂)
      hL hLM).trans ?_
    rw [hBE]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hfreq (by positivity)) hM.le
  let J := fun z => ∫ s in z..z + h, F s
  let P := fun z => ‖(T - 1) • J z + (z + h) • F (z + h) - z • F z‖ ^ 2
  have hJ : Continuous J := continuous_short_integral hF h
  have hP : Continuous P := by
    have hc₁ : Continuous (fun z => (T - 1) • J z) := hJ.const_smul (T - 1)
    have hc₂ : Continuous (fun z : ℝ => z + h) := continuous_id.add continuous_const
    have hc₃ : Continuous (fun z => z • F z) := continuous_id.smul hF
    exact ((hc₁.add (hc₂.smul (hF.comp hc₂))).sub hc₃).norm.pow 2
  have hrepr : (∫ z in L..R, ‖∫ t, b t * shortKernel z h t‖ ^ 2) =
      ∫ z in L..R, P z := by
    apply intervalIntegral.integral_congr
    intro z hz
    rw [uIcc_of_le hLR] at hz
    change ‖∫ t, b t * shortKernel z h t‖ ^ 2 = P z
    rw [kernel_regularized hT (hL.trans_le hz.1) hh₀.le hq₁]
    have hJi : J z = ∫ s in z..z + h, B (Real.log s) := by
      apply intervalIntegral.integral_congr
      intro s hs
      rw [uIcc_of_le (by linarith)] at hs
      exact hFid _ (hz.1.trans hs.1)
    simp only [P, hJi, hFid _ hz.1, hFid (z + h) (by linarith [hz.1])]
    rfl
  let j := fun z => ‖J z‖ ^ 2
  let g := fun z => ‖F z‖ ^ 2
  have hj : Continuous j := hJ.norm.pow 2
  have hf : Continuous g := hF.norm.pow 2
  have hfs : Continuous (fun z => g (z + h)) := hf.comp (continuous_id.add continuous_const)
  have hJenergy : (∫ z in L..R, j z) ≤ h ^ 2 * E :=
    interval_energy_average hF hLR hh₀
  have hFenergy : (∫ z in L..R, g z) ≤ E :=
    intervalIntegral.integral_mono_interval le_rfl hLR (by dsimp [M]; linarith)
      (Filter.Eventually.of_forall fun _ => sq_nonneg _) (hf.intervalIntegrable _ _)
  have hFsenergy : (∫ z in L..R, g (z + h)) ≤ E := by
    rw [intervalIntegral.integral_comp_add_right g]
    exact intervalIntegral.integral_mono_interval (by linarith)
      (add_le_add hLR (le_refl h)) le_rfl (Filter.Eventually.of_forall fun _ => sq_nonneg _)
      (hf.intervalIntegrable _ _)
  have hpoint : ∀ z ∈ Icc L R, P z ≤
      3 * ((T - 1) ^ 2 * j z + M ^ 2 * g (z + h) + M ^ 2 * g z) := by
    intro z hz
    have hz₀ := hL.le.trans hz.1
    have hzM : z ≤ M := hz.2.trans (by dsimp [M]; linarith)
    have hzhM : z + h ≤ M := add_le_add hz.2 (le_refl h)
    have h₁ : ‖(z + h) • F (z + h)‖ ^ 2 ≤ M ^ 2 * g (z + h) := by
      rw [norm_smul, Real.norm_of_nonneg (by linarith), mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith) hzhM 2) (sq_nonneg _)
    have h₂ : ‖z • F z‖ ^ 2 ≤ M ^ 2 * g z := by
      rw [norm_smul, Real.norm_of_nonneg hz₀, mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hz₀ hzM 2) (sq_nonneg _)
    have hj' : ‖(T - 1) • J z‖ ^ 2 = (T - 1) ^ 2 * j z := by
      rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hT₁), mul_pow]
    exact (norm_add_sub_sq _ _ _).trans (by rw [hj']; linarith)
  have henergy : (∫ z in L..R, P z) ≤ 3 * (((T - 1) ^ 2 * h ^ 2 + 2 * M ^ 2) * E) := by
    let g₁ := fun z => (T - 1) ^ 2 * j z
    let g₂ := fun z => M ^ 2 * g (z + h)
    let g₃ := fun z => M ^ 2 * g z
    have h₁ : Continuous g₁ := continuous_const.mul hj
    have h₂ : Continuous g₂ := continuous_const.mul hfs
    have h₃ : Continuous g₃ := continuous_const.mul hf
    calc
      _ ≤ ∫ z in L..R, 3 * (g₁ z + g₂ z + g₃ z) :=
        intervalIntegral.integral_mono_on hLR (hP.intervalIntegrable _ _)
          ((continuous_const.mul ((h₁.add h₂).add h₃)).intervalIntegrable _ _) hpoint
      _ = 3 * ((T - 1) ^ 2 * (∫ z in L..R, j z) +
          M ^ 2 * (∫ z in L..R, g (z + h)) + M ^ 2 * (∫ z in L..R, g z)) := by
        rw [intervalIntegral.integral_const_mul]
        congr 1
        calc
          _ = (∫ z in L..R, (g₁ + g₂) z) + ∫ z in L..R, g₃ z :=
            intervalIntegral.integral_add ((h₁.add h₂).intervalIntegrable _ _) (h₃.intervalIntegrable _ _)
          _ = ((∫ z in L..R, g₁ z) + ∫ z in L..R, g₂ z) + ∫ z in L..R, g₃ z := by
            have he := intervalIntegral.integral_add
              (h₁.intervalIntegrable (μ := volume) L R) (h₂.intervalIntegrable L R)
            exact congrArg (fun x : ℝ => x + ∫ z in L..R, g₃ z) he
          _ = _ := by simp only [g₁, g₂, g₃, intervalIntegral.integral_const_mul]
      _ ≤ _ := by
        have h₁' := mul_le_mul_of_nonneg_left hJenergy (sq_nonneg (T - 1))
        have h₂' := mul_le_mul_of_nonneg_left hFsenergy (sq_nonneg M)
        have h₃' := mul_le_mul_of_nonneg_left hFenergy (sq_nonneg M)
        linarith
  have hsize : (T - 1) ^ 2 * h ^ 2 + 2 * M ^ 2 ≤ (1 + 2 * (d + 1) ^ 2) * X ^ 2 := by
    have h₁ := pow_le_pow_left₀ (sub_nonneg.mpr hT₁) (by linarith : T - 1 ≤ T) 2
    have h₂ := pow_le_pow_left₀ hM.le hMmax 2
    rw [mul_pow] at h₂
    have h₃ := mul_le_mul_of_nonneg_right h₁ (sq_nonneg h)
    have hTx : T ^ 2 * h ^ 2 = X ^ 2 := by rw [← mul_pow, hTh]
    rw [hTx] at h₃
    linarith
  have hUV : 0 ≤ (U + T * V) / T ^ 2 := by positivity
  have hE' : E ≤ ((d + 1) * X) * (2 * Real.pi * (5 * ((U + T * V) / T ^ 2))) :=
    hE.trans (mul_le_mul_of_nonneg_right hMmax (by positivity))
  change X⁻¹ * (∫ z in L..R, ‖∫ t, b t * shortKernel z h t‖ ^ 2) ≤ _
  rw [hrepr]
  calc
    _ ≤ X⁻¹ * (3 * (((T - 1) ^ 2 * h ^ 2 + 2 * M ^ 2) * E)) :=
      mul_le_mul_of_nonneg_left henergy (by positivity)
    _ ≤ X⁻¹ * (3 * (((1 + 2 * (d + 1) ^ 2) * X ^ 2) *
        (((d + 1) * X) * (2 * Real.pi * (5 * ((U + T * V) / T ^ 2)))))) := by
      gcongr
    _ = _ := by
      dsimp [T]
      field_simp
      ring

theorem shortEnergy : shortEnergyStatement := by
  obtain ⟨C, hC, hbound⟩ := shortEnergyOn 1 2 (by norm_num) (by norm_num)
  refine ⟨C, hC, ?_⟩
  intro X h U V b hh hX hU hV hb hb₂ hg
  simpa only [one_mul] using hbound X h U V b hh hX hU hV hb hb₂ hg

end

end LocalUniformity.Gshort
