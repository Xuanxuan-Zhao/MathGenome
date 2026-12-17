import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.HSmoothing
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.HLaplace
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma

open MeasureTheory Set Filter Complex
open scoped Topology

namespace ArithmeticShiftLaws.HSmoothing

private noncomputable def phase (u t : ℝ) : ℂ :=
  Complex.exp ((u : ℂ) * Complex.I * (t : ℂ))

private theorem phase_norm (u t : ℝ) : ‖phase u t‖ = 1 := by
  unfold phase
  rw [show (u : ℂ) * Complex.I * (t : ℂ) = ((u * t : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

private theorem centered_measurable_bounded {Q : ℕ} (b : ZMod Q) :
    Measurable (HLaplace.Spec.centeredPsi b) ∧
      ∀ t, ‖HLaplace.Spec.centeredPsi b t‖ ≤
        Real.log 4 + 4 + ‖HProgression.Spec.progressionConstant Q‖ := by
  obtain ⟨hm, hb⟩ := HLaplace.normalizedPsi_bounds b
  refine ⟨hm.sub (Measurable.ite measurableSet_Ici measurable_const measurable_const), ?_⟩
  intro t
  apply (norm_sub_le _ _).trans
  apply add_le_add
  · rw [Real.norm_of_nonneg (hb t).1]
    exact (hb t).2
  · split <;> simp

private theorem damped_identity {Q : ℕ} (b : ZMod Q) {K : ℝ → ℝ} {k : ℝ → ℂ}
    (hk : Continuous k) (hks : HasCompactSupport k)
    (hrep : ∀ v : ℝ, (K v : ℂ) = ∫ u : ℝ, k u * Complex.exp (Complex.I * (u : ℂ) * v))
    (T : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    (∫ t in Ici (0 : ℝ), Complex.exp (-(σ : ℂ) * (t : ℂ)) *
        (HLaplace.Spec.centeredPsi b t : ℂ) * (K (t - T) : ℂ)) =
      ∫ u : ℝ, k u * HLaplace.Spec.laplace b ((σ : ℂ) + (-(u : ℝ) : ℂ) * Complex.I) *
        phase (-u) T := by
  let d : ℝ → ℂ := fun t ↦ Complex.exp (-(σ : ℂ) * (t : ℂ)) *
    (HLaplace.Spec.centeredPsi b t : ℂ)
  have hd : IntegrableOn d (Ici 0) :=
    (HLaplace.laplace_series b (show 0 < (σ : ℂ).re by simpa)).1
  let F : ℝ × ℝ → ℂ := fun p ↦ d p.1 * (k p.2 * phase p.2 (p.1 - T))
  -- The oscillatory factor has modulus one, leaving a product of two integrable norms.
  have hF : Integrable F ((volume.restrict (Ici 0)).prod volume) := by
    apply (hd.norm.mul_prod (hk.integrable_of_hasCompactSupport hks).norm).mono'
    · have hdmeas : Measurable d :=
        (show Continuous (fun t : ℝ ↦ Complex.exp (-(σ : ℂ) * (t : ℂ))) by
          fun_prop).measurable.mul
          (Complex.continuous_ofReal.measurable.comp (centered_measurable_bounded b).1)
      exact (hdmeas.comp measurable_fst |>.mul
        (hk.measurable.comp measurable_snd |>.mul
          (show Continuous (fun p : ℝ × ℝ ↦ phase p.2 (p.1 - T)) by
            unfold phase
            fun_prop).measurable)).aestronglyMeasurable
    · exact Eventually.of_forall fun p ↦ by
        simp [F, phase_norm]
  calc
    _ = ∫ t in Ici (0 : ℝ), ∫ u : ℝ, F (t, u) := by
      congr 1
      funext t
      change d t * _ = _
      rw [hrep, ← integral_const_mul]
      apply integral_congr_ae
      exact Eventually.of_forall fun u ↦ by simp [F, phase, mul_comm Complex.I (u : ℂ)]
    _ = ∫ u : ℝ, ∫ t in Ici (0 : ℝ), F (t, u) := integral_integral_swap hF
    _ = _ := by
      apply integral_congr_ae
      refine Eventually.of_forall fun u ↦ ?_
      dsimp only
      unfold HLaplace.Spec.laplace
      rw [← integral_const_mul, ← integral_mul_const]
      apply integral_congr_ae
      refine Eventually.of_forall fun t ↦ ?_
      simp only [F, d, phase]
      have he : Complex.exp (-(σ : ℂ) * (t : ℂ)) *
          Complex.exp ((u : ℂ) * Complex.I * ((t - T : ℝ) : ℂ)) =
          Complex.exp (-((σ : ℂ) + ((-u : ℝ) : ℂ) * Complex.I) * (t : ℂ)) *
            Complex.exp (((-u : ℝ) : ℂ) * Complex.I * (T : ℂ)) := by
        rw [← Complex.exp_add, ← Complex.exp_add]
        congr 1
        push_cast
        ring
      calc
        _ = (k u * (HLaplace.Spec.centeredPsi b t : ℂ)) *
            (Complex.exp (-(σ : ℂ) * (t : ℂ)) *
              Complex.exp ((u : ℂ) * Complex.I * ((t - T : ℝ) : ℂ))) := by ring
        _ = _ := by rw [he]; push_cast; ring

private theorem damped_time_limit {Q : ℕ} (b : ZMod Q) {K : ℝ → ℝ}
    (hK : Continuous K) (hKi : Integrable K) (T : ℝ) :
    Tendsto (fun σ : ℝ ↦ ∫ t in Ici (0 : ℝ), Complex.exp (-(σ : ℂ) * (t : ℂ)) *
        (HLaplace.Spec.centeredPsi b t : ℂ) * (K (t - T) : ℂ)) (𝓝[>] 0)
      (𝓝 ((∫ t in Ici (0 : ℝ), HLaplace.Spec.centeredPsi b t * K (t - T)) : ℂ)) := by
  obtain ⟨hm, hb⟩ := centered_measurable_bounded b
  let C := Real.log 4 + 4 + ‖HProgression.Spec.progressionConstant Q‖
  apply tendsto_integral_filter_of_dominated_convergence (fun t ↦ C * ‖K (t - T)‖)
  · refine Eventually.of_forall fun σ ↦ ?_
    have he : Continuous (fun t : ℝ ↦ Complex.exp (-(σ : ℂ) * (t : ℂ))) := by fun_prop
    have hk : Continuous (fun t : ℝ ↦ (K (t - T) : ℂ)) := by fun_prop
    exact ((he.measurable.mul (Complex.continuous_ofReal.measurable.comp hm)).mul
      hk.measurable).aestronglyMeasurable
  · filter_upwards [(self_mem_nhdsWithin : ∀ᶠ σ : ℝ in 𝓝[>] (0 : ℝ), σ ∈ Ioi 0)] with σ hσ
    filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_exp]
    have he : Real.exp (-(σ : ℂ) * (t : ℂ)).re ≤ 1 := by
      apply Real.exp_le_one_iff.mpr
      simp only [Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.neg_im,
        Complex.ofReal_im, mul_zero, sub_zero]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (le_of_lt hσ)) ht
    calc
      _ ≤ 1 * C * ‖K (t - T)‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul he (hb t) (norm_nonneg _) zero_le_one)
          (norm_nonneg _)
      _ = _ := by rw [one_mul]
  · exact ((hKi.comp_sub_right T).norm.const_mul C).integrableOn
  · exact Eventually.of_forall fun t ↦ by
      have h : Continuous (fun σ : ℝ ↦ Complex.exp (-(σ : ℂ) * (t : ℂ)) *
          (HLaplace.Spec.centeredPsi b t : ℂ) * (K (t - T) : ℂ)) := by fun_prop
      simpa using (h.continuousWithinAt (s := Ioi (0 : ℝ)) (x := 0)).tendsto

private theorem damped_frequency_limit {Q : ℕ} [NeZero Q] (b : ZMod Q) (hb : IsUnit b)
    {k : ℝ → ℂ} (hk : Continuous k) (hks : HasCompactSupport k) (T : ℝ) :
    Tendsto (fun σ : ℝ ↦ ∫ u : ℝ,
      k u * HLaplace.Spec.laplace b ((σ : ℂ) + (-(u : ℝ) : ℂ) * Complex.I) * phase (-u) T)
      (𝓝[>] 0) (𝓝 (∫ u : ℝ, k u * HLaplace.Spec.laplaceExtension b
        (-(u : ℂ) * Complex.I) * phase (-u) T)) := by
  obtain ⟨heq, hc, hcAxis, hu⟩ := HLaplace.laplace_boundary b hb
  let B : ℝ → ℂ := fun u ↦ HLaplace.Spec.laplaceExtension b (-(u : ℂ) * Complex.I)
  let L : ℝ → ℝ → ℂ := fun σ u ↦ HLaplace.Spec.laplace b ((σ : ℂ) + (-(u : ℝ) : ℂ) * Complex.I)
  have hB : Continuous B := by
    have h := hcAxis.comp (continuous_neg : Continuous (fun u : ℝ ↦ -u))
    have hfun : B = (fun u : ℝ ↦ HLaplace.Spec.laplaceExtension b ((u : ℂ) * Complex.I)) ∘
        (fun u : ℝ ↦ -u) := by
      funext u
      simp [B]
    exact hfun ▸ h
  have hL (σ : ℝ) (hσ : 0 < σ) : Continuous (L σ) := by
    have hmem (u : ℝ) : ((σ : ℂ) + (-(u : ℝ) : ℂ) * Complex.I) ∈ {z | 0 < z.re} := by
      simpa [Complex.add_re, Complex.mul_re] using hσ
    have hpoint : L σ = fun u : ℝ ↦ HLaplace.Spec.laplaceExtension b
        ((σ : ℂ) + (-(u : ℝ) : ℂ) * Complex.I) :=
      funext fun u ↦ heq (hmem u)
    rw [hpoint]
    refine hc.comp_continuous (by fun_prop) (fun u ↦ ?_)
    change 0 ≤ ((σ : ℂ) + (-(u : ℝ) : ℂ) * Complex.I).re
    simpa [Complex.add_re, Complex.mul_re] using hσ.le
  have hU := hu (-(tsupport k)) ((show IsCompact (tsupport k) from hks).neg)
  -- Only frequencies in the reflected support of k enter the uniform boundary limit.
  have hnear : ∀ᶠ σ in 𝓝[>] (0 : ℝ), ∀ u ∈ tsupport k, dist (B u) (L σ u) < 1 := by
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hU 1 zero_lt_one] with σ hσ u hu
    simpa [B, L] using hσ (-u) (by simpa using hu)
  have hphase : Continuous (fun u : ℝ ↦ phase (-u) T) := by unfold phase; fun_prop
  change Tendsto (fun σ : ℝ ↦ ∫ u : ℝ, k u * L σ u * phase (-u) T)
    (𝓝[>] 0) (𝓝 (∫ u : ℝ, k u * B u * phase (-u) T))
  apply tendsto_integral_filter_of_dominated_convergence (fun u ↦ ‖k u‖ * (‖B u‖ + 1))
  · filter_upwards [(self_mem_nhdsWithin : ∀ᶠ σ : ℝ in 𝓝[>] (0 : ℝ), σ ∈ Ioi 0)] with σ hσ
    exact ((hk.mul (hL σ hσ)).mul hphase).aestronglyMeasurable
  · filter_upwards [hnear] with σ hσ
    refine Eventually.of_forall fun u ↦ ?_
    by_cases hu : u ∈ tsupport k
    · simp only [norm_mul, phase_norm, mul_one]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      calc
        ‖L σ u‖ ≤ dist (B u) (L σ u) + ‖B u‖ := by
          simpa only [dist_zero_right] using dist_triangle_left (L σ u) 0 (B u)
        _ ≤ 1 + ‖B u‖ := add_le_add_left (hσ u hu).le _
        _ = _ := add_comm _ _
    · simp [image_eq_zero_of_notMem_tsupport hu]
  · exact (hk.norm.mul (hB.norm.add continuous_const)).integrable_of_hasCompactSupport
      hks.norm.mul_right
  · refine Eventually.of_forall fun u ↦ ?_
    by_cases hu : u ∈ tsupport k
    · have ht : Tendsto (fun σ ↦ L σ u) (𝓝[>] (0 : ℝ)) (𝓝 (B u)) := by
        simpa only [L, B, Complex.ofReal_neg] using
          hU.tendsto_at (show -u ∈ -(tsupport k) by simpa)
      exact (tendsto_const_nhds.mul ht).mul tendsto_const_nhds
    · simp [image_eq_zero_of_notMem_tsupport hu]

theorem smoothing_identity : Spec.SmoothingIdentity := by
  intro Q _ b hb K k hK hk hks hrep T
  have hid := tendsto_nhds_unique_of_eventuallyEq (damped_time_limit b hK.1 hK.2.1 T)
    (damped_frequency_limit b hb hk hks T) (by
      filter_upwards [(self_mem_nhdsWithin : ∀ᶠ σ : ℝ in 𝓝[>] (0 : ℝ), σ ∈ Ioi 0)] with σ hσ
      exact damped_identity b hk hks hrep T hσ)
  simpa only [phase, Complex.ofReal_neg] using hid

theorem centered_smoothing_limit : Spec.CenteredSmoothingLimit := by
  intro Q _ b hb K hK
  obtain ⟨k, hk, hks, hrep⟩ := hK.2.2.2.2
  let f : ℝ → ℂ := fun u ↦ k u * HLaplace.Spec.laplaceExtension b (-(u : ℂ) * Complex.I)
  -- Mathlib uses 2π in the phase, so evaluate its transform at T / (2π).
  have hscale : Tendsto (fun T : ℝ ↦ T / (2 * Real.pi)) atTop atTop :=
    tendsto_id.atTop_div_const (by positivity)
  have hFourier := ((Real.tendsto_integral_exp_smul_cocompact f).mono_left atTop_le_cocompact).comp hscale
  have hlim : Tendsto (fun T : ℝ ↦ ∫ u : ℝ, f u * phase (-u) T) atTop (𝓝 0) := by
    refine hFourier.congr (fun T ↦ ?_)
    apply integral_congr_ae
    refine Eventually.of_forall fun u ↦ ?_
    dsimp only
    rw [Circle.smul_def, Real.fourierChar_apply, smul_eq_mul, mul_comm]
    congr 2
    push_cast
    field_simp [Real.pi_ne_zero]
  have hreal := continuous_re.continuousAt.tendsto.comp hlim
  refine (show Tendsto _ atTop (𝓝 (0 : ℝ)) by simpa only [zero_re] using hreal).congr
    (fun T ↦ ?_)
  change (∫ u : ℝ, f u * phase (-u) T).re = _
  have hid := congrArg Complex.re (smoothing_identity b hb K k hK hk hks hrep T)
  change (∫ t in Ici (0 : ℝ), (HLaplace.Spec.centeredPsi b t : ℂ) * (K (t - T) : ℂ)).re = _ at hid
  simp_rw [← Complex.ofReal_mul] at hid
  rw [integral_complex_ofReal, Complex.ofReal_re] at hid
  simpa only [f, phase, Complex.ofReal_neg] using hid.symm

private theorem kernel_mass_limit {K : ℝ → ℝ} (hK : Integrable K) :
    Tendsto (fun T : ℝ ↦ ∫ v in Ici (-T), K v) atTop (𝓝 (∫ v : ℝ, K v)) := by
  have hUnion : (⋃ T : ℝ, Ici (-T)) = (univ : Set ℝ) := by
    ext v
    simp only [mem_iUnion, mem_Ici, mem_univ, iff_true]
    exact ⟨-v, by simp⟩
  have hmono : Monotone (fun T : ℝ ↦ Ici (-T)) :=
    fun _ _ h ↦ Ici_subset_Ici.mpr (neg_le_neg h)
  simpa only [hUnion, Measure.restrict_univ] using
    (tendsto_setIntegral_of_monotone (f := K) (μ := volume)
      (fun _ ↦ measurableSet_Ici) hmono hK.integrableOn)

theorem smoothing_limit : Spec.SmoothingLimit := by
  intro Q _ b hb K hK
  let c := HProgression.Spec.progressionConstant Q
  have hlim := (centered_smoothing_limit b hb K hK).add
    (tendsto_const_nhds (x := c) |>.mul (kernel_mass_limit hK.2.1))
  rw [hK.2.2.2.1, mul_one, zero_add] at hlim
  refine hlim.congr (fun T ↦ ?_)
  have hcenter : (∫ t in Ici (0 : ℝ), HLaplace.Spec.centeredPsi b t * K (t - T)) =
      ∫ v : ℝ, HLaplace.Spec.centeredPsi b (T + v) * K v := by
    rw [← integral_indicator measurableSet_Ici]
    have hzero : (Ici (0 : ℝ)).indicator
        (fun t ↦ HLaplace.Spec.centeredPsi b t * K (t - T)) =
        fun t ↦ HLaplace.Spec.centeredPsi b t * K (t - T) := by
      funext t
      by_cases ht : 0 ≤ t
      · exact indicator_of_mem ht _
      · simp [HLaplace.Spec.centeredPsi, HLaplace.Spec.normalizedPsi, ht]
    rw [hzero]
    simpa only [add_comm T, add_sub_cancel_right] using
      (integral_add_right_eq_self (fun t ↦ HLaplace.Spec.centeredPsi b t * K (t - T)) T).symm
  change (_ + c * (∫ v in Ici (-T), K v)) = _
  rw [hcenter, ← integral_const_mul, ← integral_indicator measurableSet_Ici]
  obtain ⟨hgm, hgbounds⟩ := centered_measurable_bounded b
  have hgK : Integrable (fun v ↦ HLaplace.Spec.centeredPsi b (T + v) * K v) := by
    apply (hK.2.1.norm.const_mul (Real.log 4 + 4 + ‖c‖)).mono'
    · exact ((hgm.comp (continuous_const.add continuous_id).measurable).mul
        hK.1.measurable).aestronglyMeasurable
    · exact Eventually.of_forall fun v ↦ by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hgbounds _) (norm_nonneg _)
  have hcK : Integrable ((Ici (-T)).indicator (fun v ↦ c * K v)) :=
    (hK.2.1.const_mul c).indicator measurableSet_Ici
  rw [← integral_add hgK hcK]
  apply integral_congr_ae
  refine Eventually.of_forall fun v ↦ ?_
  by_cases hv : v ∈ Ici (-T)
  · have ht : 0 ≤ T + v := by
      have : -T ≤ v := hv
      linarith
    simp only [indicator_of_mem hv, HLaplace.Spec.centeredPsi, ite_eq_left ht, c]
    ring
  · have ht : ¬ 0 ≤ T + v := by simpa [neg_le_iff_add_nonneg, add_comm] using hv
    simp [indicator_of_notMem hv, HLaplace.Spec.centeredPsi, ht]

end ArithmeticShiftLaws.HSmoothing
