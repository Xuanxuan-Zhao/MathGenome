import MathGenome.Internal.HarmonicAnalysis01.AN06.Fourier.PoissonKernel
import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Fourier.CircleKernelDomination
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology

namespace AN06.Fourier

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

open CircleKernelDominationSpec (μ)

private abbrev UnitCircle := CircleKernelDominationSpec.Circle

abbrev circleMaximal := CircleKernelDominationSpec.circleMaximal
abbrev CircleLebesgueValue := CircleKernelDominationSpec.CircleLebesgueValue
abbrev CircleKernelEnvelope := CircleKernelDominationSpec.CircleKernelEnvelope

private lemma exists_centered_rep (u : UnitCircle) :
    ∃ t : ℝ, (t : UnitCircle) = u ∧ |t| ≤ 1 / 2 ∧ dist u 0 = |t| := by
  let t := AddCircle.equivIoc (1 : ℝ) (-(1 / 2)) u
  have ht : |(t : ℝ)| ≤ 1 / 2 := abs_le.mpr ⟨t.2.1.le, by linarith [t.2.2]⟩
  have htu : ((t : ℝ) : UnitCircle) = u := AddCircle.coe_equivIoc
  refine ⟨t, htu, ht, ?_⟩
  rw [← htu, dist_zero_right]
  exact (AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).2 (by simpa using ht)

private lemma abs_le_sine (t : ℝ) (ht : |t| ≤ 1 / 2) :
    2 * |t| ≤ |Real.sin (Real.pi * t)| := by
  have h := Real.le_sin_mul (x := 2 * |t|) (by positivity) (by linarith)
  rw [show Real.pi / 2 * (2 * |t|) = Real.pi * |t| by ring] at h
  have he : Real.pi * |t| = |Real.pi * t| := by rw [abs_mul, abs_of_pos Real.pi_pos]
  rw [he, ← Real.abs_sin_eq_sin_abs_of_abs_le_pi (by rw [← he]; nlinarith [Real.pi_pos])] at h
  exact h

private lemma first_mode_chord (u : UnitCircle) : 2 * dist u 0 ≤ ‖fourier 1 u - 1‖ := by
  obtain ⟨t, rfl, ht, hd⟩ := exists_centered_rep u
  rw [hd, fourier_coe_apply]
  simp only [Int.cast_one, Complex.ofReal_one, mul_one, div_one]
  rw [show (2 * (Real.pi : ℂ) * Complex.I * (t : ℂ)) =
      Complex.I * ((2 * Real.pi * t : ℝ) : ℂ) by push_cast; ring]
  rw [Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 2),
    show 2 * Real.pi * t / 2 = Real.pi * t by ring]
  linarith [abs_le_sine t ht, abs_nonneg t]

private lemma mode_nat_eq_pow (u : UnitCircle) (j : ℕ) :
    fourier (j : ℤ) u = (fourier 1 u) ^ j := by
  induction j with
  | zero => simp
  | succ j ih => rw [Nat.cast_succ, fourier_add, ih, pow_succ]

theorem fejerKernel_envelope : CircleKernelDominationSpec.FejerKernelEnvelope := by
  refine ⟨4, by norm_num, fun N u => ⟨(fejerKernel_nonnegative N u).2, ?_⟩⟩
  let s : ℝ := (N + 1 : ℝ)⁻¹
  let S : ℂ := ∑ j ∈ Finset.range (N + 1), (fourier 1 u) ^ j
  have hs : 0 < s := by dsimp [s]; positivity
  have hS : ‖S‖ ≤ (N + 1 : ℝ) := by
    calc
      ‖S‖ ≤ ∑ j ∈ Finset.range (N + 1), ‖(fourier 1 u) ^ j‖ :=
        norm_sum_le _ _
      _ = _ := by simp [norm_pow]
  have hds : dist u 0 * ‖S‖ ≤ 1 := by
    have hgeom : S * (fourier 1 u - 1) = (fourier 1 u) ^ (N + 1) - 1 :=
      geom_sum_mul (fourier 1 u) (N + 1)
    have hh : ‖S‖ * ‖fourier 1 u - 1‖ ≤ 2 := by
      rw [← norm_mul, hgeom]
      calc
        _ ≤ ‖(fourier 1 u) ^ (N + 1)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ = 2 := by simp [norm_pow]; norm_num
    have hd := mul_le_mul_of_nonneg_left (first_mode_chord u) (norm_nonneg S)
    nlinarith
  have hsum : (s + dist u 0) * ‖S‖ ≤ 2 := by
    have h := mul_le_mul_of_nonneg_left hS hs.le
    have hsn : s * (N + 1 : ℝ) = 1 := inv_mul_cancel₀ (by positivity)
    rw [hsn] at h
    linarith [show (s + dist u 0) * ‖S‖ = s * ‖S‖ + dist u 0 * ‖S‖ by ring]
  change (fejerKernel N u).re ≤ 4 * s / (s + dist u 0) ^ 2
  have hform : (fejerKernel N u).re = s * ‖S‖ ^ 2 := by
    simp only [fejerKernel, FejerKernelSpec.fejerKernel, Complex.ofReal_re, mode_nat_eq_pow]
    rfl
  rw [hform, le_div_iff₀ (by positivity)]
  have hsq := pow_le_pow_left₀ (mul_nonneg (add_nonneg hs.le dist_nonneg) (norm_nonneg S)) hsum 2
  rw [mul_pow] at hsq
  convert mul_le_mul_of_nonneg_left hsq hs.le using 1 <;> ring

theorem poissonKernel_envelope : CircleKernelDominationSpec.PoissonKernelEnvelope := by
  refine ⟨8, by norm_num, fun r hr hr1 u => ⟨poissonKernel_nonnegative r hr hr1 u, ?_⟩⟩
  obtain ⟨t, rfl, ht, hd⟩ := exists_centered_rep u
  let s : ℝ := 1 - r
  let b : ℝ := |Real.sin (Real.pi * t)|
  let D : ℝ := s ^ 2 + 4 * r * b ^ 2
  have hs : 0 < s := sub_pos.mpr hr1
  have hD : 0 < D := by dsimp [D]; positivity
  have hden : 1 - 2 * r * Real.cos (2 * Real.pi * t) + r ^ 2 = D := by
    rw [show 2 * Real.pi * t = 2 * (Real.pi * t) by ring, Real.cos_two_mul]
    have htrig := Real.sin_sq_add_cos_sq (Real.pi * t)
    dsimp [D, b, s]
    rw [sq_abs]
    rw [show Real.cos (Real.pi * t) ^ 2 = 1 - Real.sin (Real.pi * t) ^ 2 by linarith]
    ring
  have hab : (s + |t|) ^ 2 ≤ 4 * D := by
    have hbase : s ^ 2 ≤ D := le_add_of_nonneg_right (by positivity)
    by_cases hrhalf : r < 1 / 2
    · have ht' : |t| ≤ s := by dsimp [s]; linarith
      calc
        _ ≤ (2 * s) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) _
        _ ≤ _ := by linarith [show (2 * s) ^ 2 = 4 * s ^ 2 by ring]
    · have hb : |t| ≤ b := by dsimp [b]; linarith [abs_le_sine t ht, abs_nonneg t]
      have hb' := pow_le_pow_left₀ (abs_nonneg t) hb 2
      have hb'' : b ^ 2 ≤ 4 * r * b ^ 2 := by
        nlinarith [mul_nonneg (show 0 ≤ 4 * r - 1 by linarith) (sq_nonneg b)]
      have hsd : s ^ 2 + |t| ^ 2 ≤ D := by dsimp [D]; linarith
      nlinarith [sq_nonneg (s - |t|)]
  change poissonKernel r (t : UnitCircle) ≤ 8 * s / (s + dist (t : UnitCircle) 0) ^ 2
  rw [poissonKernel_formula, hden, hd, div_le_div_iff₀ hD (by positivity)]
  calc
    (1 - r ^ 2) * (s + |t|) ^ 2 ≤ (2 * s) * (s + |t|) ^ 2 := by
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      dsimp [s]
      nlinarith [sq_nonneg (1 - r)]
    _ ≤ (2 * s) * (4 * D) := mul_le_mul_of_nonneg_left hab (by positivity)
    _ = _ := by ring

theorem poissonKernel_shifted_envelope : CircleKernelDominationSpec.PoissonKernelShiftedEnvelope := by
  intro A hA
  obtain ⟨C, hC, hP⟩ := poissonKernel_envelope
  refine ⟨C * (A + 1) ^ 2, by positivity, fun r hr hr1 h hh u => ?_⟩
  let s := 1 - r
  have hs : 0 < s := sub_pos.mpr hr1
  have htri : dist u 0 ≤ dist (u - h) 0 + dist h 0 := by
    simpa only [dist_zero_right, sub_add_cancel] using norm_add_le (u - h) h
  have hdist : s + dist u 0 ≤ (A + 1) * (s + dist (u - h) 0) := by
    change dist h 0 ≤ A * s at hh
    nlinarith [mul_nonneg hA.le (dist_nonneg (x := u - h) (y := (0 : UnitCircle)))]
  refine ⟨(hP r hr hr1 (u - h)).1, (hP r hr hr1 (u - h)).2.trans ?_⟩
  change C * s / (s + dist (u - h) 0) ^ 2 ≤
    C * (A + 1) ^ 2 * s / (s + dist u 0) ^ 2
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hd := pow_le_pow_left₀ (add_nonneg hs.le dist_nonneg) hdist 2
  rw [mul_pow] at hd
  convert mul_le_mul_of_nonneg_left hd (mul_nonneg hC.le hs.le) using 1; ring

/-- Haar probability assigns length `min 1 (2 * ρ)` to a centered closed ball. -/
theorem circleHaar_closedBall (x : AddCircle (1 : ℝ)) (ρ : ℝ) :
    μ (closedBall x ρ) = ENNReal.ofReal (min 1 (2 * ρ)) := by
  have h := AddCircle.volume_eq_smul_haarAddCircle (T := (1 : ℝ))
  rw [ENNReal.ofReal_one, one_smul] at h
  change AddCircle.haarAddCircle (closedBall x ρ) = _
  rw [← h, AddCircle.volume_closedBall]

/-- Closed and open circular balls yield the same centered averages. -/
theorem circleLebesgueValue_iff_openBall (f : AddCircle (1 : ℝ) → ℂ)
    (x : AddCircle (1 : ℝ)) (L : ℂ) :
    CircleLebesgueValue f x L ↔
      Tendsto (fun ρ : ℝ => (∫ y in ball x ρ, ‖f y - L‖ ∂μ) / μ.real (ball x ρ))
        (𝓝[>] 0) (𝓝 0) := by
  have hvol := AddCircle.volume_eq_smul_haarAddCircle (T := (1 : ℝ))
  rw [ENNReal.ofReal_one, one_smul] at hvol
  have hball (ρ : ℝ) : closedBall x ρ =ᵐ[μ] ball x ρ := by
    change closedBall x ρ =ᵐ[AddCircle.haarAddCircle] ball x ρ
    rw [← hvol]
    exact AddCircle.closedBall_ae_eq_ball
  have he :
      (fun ρ : ℝ => (∫ y in closedBall x ρ, ‖f y - L‖ ∂μ) / μ.real (closedBall x ρ)) =
      (fun ρ : ℝ => (∫ y in ball x ρ, ‖f y - L‖ ∂μ) / μ.real (ball x ρ)) := by
    funext ρ
    simp only [setIntegral_congr_set (hball ρ), measureReal_def, measure_congr (hball ρ)]
  change Tendsto _ _ _ ↔ _
  rw [he]

private lemma circleHaar_real_closedBall (x : UnitCircle) {ρ : ℝ} (hρ : 0 < ρ) :
    μ.real (closedBall x ρ) = min 1 (2 * ρ) := by
  rw [measureReal_def, circleHaar_closedBall, ENNReal.toReal_ofReal (by positivity)]

private lemma reflect_ball (x : UnitCircle) (ρ : ℝ) (g : UnitCircle → ℝ) :
    (∫ u in closedBall 0 ρ, g (x - u) ∂μ) = ∫ y in closedBall x ρ, g y ∂μ := by
  have hpre : (fun u => x - u) ⁻¹' closedBall x ρ = closedBall 0 ρ := by
    ext u
    simp [dist_eq_norm]
  rw [← hpre]
  exact (μ.measurePreserving_sub_left x).setIntegral_preimage_emb
    (MeasurableEquiv.subLeft x).measurableEmbedding g _

private lemma kernel_le_of_radius {C s : ℝ} {K : UnitCircle → ℝ}
    (hC : 0 ≤ C) (hs : 0 < s) (hK : CircleKernelEnvelope C s K)
    (a : ℝ) (ha : 0 < a) (u : UnitCircle) (hau : a ≤ s + dist u 0) :
    K u ≤ C * s / a ^ 2 :=
  (hK u).2.trans <| div_le_div_of_nonneg_left (by positivity)
    (by positivity) (pow_le_pow_left₀ ha.le hau _)

private lemma integrable_kernel_mul {C s : ℝ} {K g : UnitCircle → ℝ}
    (hC : 0 ≤ C) (hs : 0 < s) (hK : CircleKernelEnvelope C s K)
    (hKi : Integrable K μ) (hg : Integrable g μ) :
    Integrable (fun u => K u * g u) μ :=
  hg.bdd_mul hKi.aestronglyMeasurable (Eventually.of_forall fun u => by
    rw [Real.norm_eq_abs, abs_of_nonneg (hK u).1]
    exact kernel_le_of_radius hC hs hK s hs u (le_add_of_nonneg_right dist_nonneg))

private lemma integrable_mul_complex_kernel {C s : ℝ} {K : UnitCircle → ℝ}
    {g : UnitCircle → ℂ} (hC : 0 ≤ C) (hs : 0 < s) (hK : CircleKernelEnvelope C s K)
    (hKi : Integrable K μ) (hg : Integrable g μ) :
    Integrable (fun u => g u * (K u : ℂ)) μ := by
  have hcast : Integrable (fun u => (K u : ℂ)) μ := hKi.ofReal
  have hh := hg.bdd_mul hcast.aestronglyMeasurable (c := C * s / s ^ 2)
    (Eventually.of_forall fun u => by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hK u).1]
      exact kernel_le_of_radius hC hs hK s hs u (le_add_of_nonneg_right dist_nonneg))
  simpa only [mul_comm] using hh

private lemma integral_kernel_mul_le {C s : ℝ} {K g : UnitCircle → ℝ}
    (hC : 0 ≤ C) (hs : 0 < s) (hK : CircleKernelEnvelope C s K)
    (hKi : Integrable K μ) (hg : Integrable g μ) (hg₀ : ∀ u, 0 ≤ g u)
    {M : ℝ} (hM : 0 ≤ M)
    (hgball : ∀ a : ℝ, 0 < a → (∫ u in closedBall 0 a, g u ∂μ) ≤ 2 * a * M) :
    (∫ u, K u * g u ∂μ) ≤ 10 * C * M := by
  let J (a : ℝ) := ∫ u in closedBall 0 a, K u * g u ∂μ
  have hi := integrable_kernel_mul hC hs hK hKi hg
  have hJ₀ : J s ≤ 2 * C * M := by
    calc
      J s ≤ ∫ u in closedBall 0 s, (C * s / s ^ 2) * g u ∂μ := by
        apply setIntegral_mono_on hi.integrableOn (hg.const_mul _).integrableOn measurableSet_closedBall
        intro u _
        exact mul_le_mul_of_nonneg_right
          (kernel_le_of_radius hC hs hK s hs u (le_add_of_nonneg_right dist_nonneg)) (hg₀ u)
      _ = (C * s / s ^ 2) * (∫ u in closedBall 0 s, g u ∂μ) := integral_const_mul _ _
      _ ≤ (C * s / s ^ 2) * (2 * s * M) :=
        mul_le_mul_of_nonneg_left (hgball s hs) (by positivity)
      _ = _ := by field_simp
  have hstep (a : ℝ) (ha : 0 < a) :
      J (2 * a) - J a ≤ (C * s / a ^ 2) * (2 * (2 * a) * M) := by
    let annulus := closedBall (0 : UnitCircle) (2 * a) \ closedBall 0 a
    have hannulus : MeasurableSet annulus := measurableSet_closedBall.diff measurableSet_closedBall
    have hsub : closedBall (0 : UnitCircle) a ⊆ closedBall 0 (2 * a) :=
      closedBall_subset_closedBall (by linarith)
    calc
      J (2 * a) - J a = ∫ u in annulus, K u * g u ∂μ :=
        (setIntegral_sdiff measurableSet_closedBall hi.integrableOn hsub).symm
      _ ≤ ∫ u in annulus, (C * s / a ^ 2) * g u ∂μ := by
        apply setIntegral_mono_on hi.integrableOn (hg.const_mul _).integrableOn hannulus
        intro u hu
        have hdu : a < dist u 0 := lt_of_not_ge (fun h => hu.2 (mem_closedBall.mpr h))
        exact mul_le_mul_of_nonneg_right
          (kernel_le_of_radius hC hs hK a ha u (by linarith)) (hg₀ u)
      _ ≤ ∫ u in closedBall 0 (2 * a), (C * s / a ^ 2) * g u ∂μ := by
        apply setIntegral_mono_set (hg.const_mul _).integrableOn
        · exact Eventually.of_forall fun u => mul_nonneg (by positivity) (hg₀ u)
        · exact Eventually.of_forall fun u hu => hu.1
      _ = (C * s / a ^ 2) * (∫ u in closedBall 0 (2 * a), g u ∂μ) := integral_const_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left (hgball _ (by positivity)) (by positivity)
  have hJn (n : ℕ) : J ((2 : ℝ) ^ n * s) ≤ (10 - 8 / (2 : ℝ) ^ n) * C * M := by
    induction n with
    | zero => simpa only [pow_zero, one_mul, div_one, show (10 : ℝ) - 8 = 2 by norm_num] using hJ₀
    | succ n ih =>
      let p : ℝ := (2 : ℝ) ^ n
      have hp : 0 < p := by dsimp [p]; positivity
      have hh := hstep (p * s) (mul_pos hp hs)
      have he : (C * s / (p * s) ^ 2) * (2 * (2 * (p * s)) * M) = 4 / p * C * M := by
        field_simp
        ring
      rw [he] at hh
      change J (p * s) ≤ (10 - 8 / p) * C * M at ih
      rw [pow_succ']
      change J ((2 * p) * s) ≤ (10 - 8 / (2 * p)) * C * M
      rw [mul_assoc]
      calc
        _ ≤ J (p * s) + 4 / p * C * M := by linarith
        _ ≤ (10 - 8 / p) * C * M + 4 / p * C * M := add_le_add_left ih _
        _ = _ := by field_simp; ring
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ((1 / 2 : ℝ) / s) (by norm_num : (1 : ℝ) < 2)
  have hn' := ((div_lt_iff₀ hs).mp hn).le
  have hu : closedBall (0 : UnitCircle) ((2 : ℝ) ^ n * s) = univ :=
    AddCircle.closedBall_eq_univ_of_half_period_le 1 one_ne_zero 0 (by simpa using hn')
  have hj := hJn n
  dsimp [J] at hj
  rw [hu, Measure.restrict_univ] at hj
  exact hj.trans <| mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (sub_le_self _ (by positivity)) hC) hM

private lemma norm_convolution_le_kernel_integral {C s : ℝ} {K : UnitCircle → ℝ}
    (hK : CircleKernelEnvelope C s K) (f : UnitCircle → ℂ) (x : UnitCircle) :
    ‖P102.Periodic.Expected.convolution 1 f (fun u => (K u : ℂ)) x‖ ≤
      ∫ u, K u * ‖f (x - u)‖ ∂μ := by
  unfold P102.Periodic.Expected.convolution
  have he (u : UnitCircle) : ‖f (x - u) * (K u : ℂ)‖ = K u * ‖f (x - u)‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hK u).1, mul_comm]
  simpa only [he] using norm_integral_le_integral_norm (fun u => f (x - u) * (K u : ℂ))

private lemma ball_integral_le_maximal {f : UnitCircle → ℂ}
    (hf : Integrable f μ) {x : UnitCircle} (hx : circleMaximal f x ≠ ∞)
    (a : ℝ) (ha : 0 < a) :
    (∫ y in closedBall x a, ‖f y‖ ∂μ) ≤ (2 * a) * (circleMaximal f x).toReal := by
  let m := min 1 (2 * a)
  have hm : 0 < m := by dsimp [m]; positivity
  have havg :
      ENNReal.ofReal ((∫ y in closedBall x a, ‖f y‖ ∂μ) / m) ≤ circleMaximal f x := by
    rw [ENNReal.ofReal_div_of_pos hm,
      ofReal_integral_eq_lintegral_ofReal hf.norm.integrableOn (Eventually.of_forall fun y => norm_nonneg _),
      ← circleHaar_closedBall]
    exact le_iSup (fun ρ : {ρ : ℝ // 0 < ρ} =>
      (∫⁻ y in closedBall x ρ.1, ENNReal.ofReal ‖f y‖ ∂μ) / μ (closedBall x ρ.1)) ⟨a, ha⟩
  have h := (div_le_iff₀ hm).mp ((ENNReal.ofReal_le_iff_le_toReal hx).mp havg)
  calc
    _ ≤ (circleMaximal f x).toReal * m := h
    _ ≤ (circleMaximal f x).toReal * (2 * a) :=
      mul_le_mul_of_nonneg_left (min_le_right _ _) ENNReal.toReal_nonneg
    _ = _ := mul_comm _ _

theorem circleKernel_maximal_bound : CircleKernelDominationSpec.CircleKernelMaximalBound := by
  refine ⟨10, by norm_num, ?_⟩
  intro C s hC hs K hKi hK f hf x
  change _ ≤ ENNReal.ofReal (10 * C) * circleMaximal f x
  by_cases hC₀ : C = 0
  · subst C
    have he : K = 0 := funext fun u => le_antisymm (by simpa using (hK u).2) (hK u).1
    simp [he, P102.Periodic.Expected.convolution]
  by_cases hx : circleMaximal f x = ∞
  · have hCpos := lt_of_le_of_ne hC (Ne.symm hC₀)
    rw [hx, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (mul_pos (by norm_num) hCpos)).ne']
    exact le_top
  let g (u : UnitCircle) := ‖f (x - u)‖
  have hgi : Integrable g μ :=
    ((μ.measurePreserving_sub_left x).integrable_comp hf.norm.aestronglyMeasurable).2 hf.norm
  have hball (a : ℝ) (ha : 0 < a) : (∫ u in closedBall 0 a, g u ∂μ) ≤
      2 * a * (circleMaximal f x).toReal := by
    rw [reflect_ball x a (fun y => ‖f y‖)]
    exact ball_integral_le_maximal hf hx a ha
  have hb := (norm_convolution_le_kernel_integral hK f x).trans
    (integral_kernel_mul_le hC hs hK hKi hgi (fun _ => norm_nonneg _) ENNReal.toReal_nonneg hball)
  rw [← ENNReal.ofReal_toReal hx, ← ENNReal.ofReal_mul (by positivity : 0 ≤ 10 * C)]
  exact ENNReal.ofReal_le_ofReal hb

private lemma norm_convolution_sub_le {C s : ℝ} {K : UnitCircle → ℝ}
    (hC : 0 ≤ C) (hs : 0 < s) (hK : CircleKernelEnvelope C s K)
    (hKi : Integrable K μ) (hMass : (∫ u, K u ∂μ) = 1)
    (f : UnitCircle → ℂ) (hf : Integrable f μ) (x : UnitCircle) (L : ℂ) :
    ‖P102.Periodic.Expected.convolution 1 f (fun u => (K u : ℂ)) x - L‖ ≤
      ∫ u, K u * ‖f (x - u) - L‖ ∂μ := by
  have hfx : Integrable (fun u => f (x - u)) μ :=
    ((μ.measurePreserving_sub_left x).integrable_comp hf.aestronglyMeasurable).2 hf
  have he :
      P102.Periodic.Expected.convolution 1 (fun y => f y - L) (fun u => (K u : ℂ)) x =
        P102.Periodic.Expected.convolution 1 f (fun u => (K u : ℂ)) x - L := by
    unfold P102.Periodic.Expected.convolution
    change (∫ u, (f (x - u) - L) * (K u : ℂ) ∂μ) = (∫ u, f (x - u) * (K u : ℂ) ∂μ) - L
    simp only [sub_mul]
    calc
      _ = (∫ u, f (x - u) * (K u : ℂ) ∂μ) - (∫ u, L * (K u : ℂ) ∂μ) :=
        integral_sub (integrable_mul_complex_kernel hC hs hK hKi hfx) (hKi.ofReal.const_mul L)
      _ = _ := by
        rw [integral_const_mul, integral_complex_ofReal, hMass, Complex.ofReal_one, mul_one]
  rw [← he]
  exact norm_convolution_le_kernel_integral hK (fun y => f y - L) x

theorem circleKernel_lebesgue_recovery : CircleKernelDominationSpec.CircleKernelLebesgueRecovery := by
  intro C hC f hf x L hx ε hε
  let η := ε / (2 * (10 * C + 1))
  have hη : 0 < η := by dsimp [η]; positivity
  have hηsmall : 10 * C * η < ε / 2 := by
    have he : η * (2 * (10 * C + 1)) = ε := by
      dsimp [η]
      field_simp
    nlinarith
  have hlocal := Metric.tendsto_nhds.mp hx η hη
  rw [eventually_nhdsWithin_iff] at hlocal
  obtain ⟨d, hd, hlocal⟩ := Metric.mem_nhds_iff.mp hlocal
  let a := d / 2
  have ha : 0 < a := by dsimp [a]; positivity
  let g (u : UnitCircle) := ‖f (x - u) - L‖
  have hg₀ (u : UnitCircle) : 0 ≤ g u := norm_nonneg _
  have hfi : Integrable (fun y => ‖f y - L‖) μ := (hf.sub (integrable_const L)).norm
  have hg : Integrable g μ :=
    ((μ.measurePreserving_sub_left x).integrable_comp hfi.aestronglyMeasurable).2 hfi
  have hsmall (r : ℝ) (hr : 0 < r) (hra : r ≤ a) :
      (∫ u in closedBall 0 r, g u ∂μ) ≤ 2 * r * η := by
    have hrd : r < d := by dsimp [a] at hra; linarith
    have h := hlocal (show r ∈ ball 0 d by
      simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos hr] using hrd) (show r ∈ Ioi 0 from hr)
    simp only [dist_zero_right, Real.norm_eq_abs] at h
    have hh : (∫ y in closedBall x r, ‖f y - L‖ ∂μ) / μ.real (closedBall x r) ≤ η :=
      (le_abs_self _).trans h.le
    rw [reflect_ball x r (fun y => ‖f y - L‖)]
    rw [circleHaar_real_closedBall x hr] at hh
    calc
      _ ≤ η * min 1 (2 * r) := (div_le_iff₀ (by positivity)).mp hh
      _ ≤ η * (2 * r) := mul_le_mul_of_nonneg_left (min_le_right _ _) hη.le
      _ = _ := by ring
  let near := closedBall (0 : UnitCircle) a
  let g₀ := near.indicator g
  have hg₀i : Integrable g₀ μ := hg.indicator measurableSet_closedBall
  have hg₀pos (u : UnitCircle) : 0 ≤ g₀ u := indicator_nonneg (fun _ _ => hg₀ _) _
  have hnear (r : ℝ) (hr : 0 < r) : (∫ u in closedBall 0 r, g₀ u ∂μ) ≤ 2 * r * η := by
    by_cases hra : r ≤ a
    · have he : (∫ u in closedBall 0 r, g₀ u ∂μ) = ∫ u in closedBall 0 r, g u ∂μ := by
        apply setIntegral_congr_fun measurableSet_closedBall
        intro u hu
        exact indicator_of_mem (closedBall_subset_closedBall hra hu) _
      exact he.trans_le (hsmall r hr hra)
    · have he : (∫ u, g₀ u ∂μ) = ∫ u in near, g u ∂μ :=
        integral_indicator measurableSet_closedBall
      calc
        _ ≤ ∫ u, g₀ u ∂μ := setIntegral_le_integral hg₀i (Eventually.of_forall hg₀pos)
        _ = _ := he
        _ ≤ 2 * a * η := hsmall a ha le_rfl
        _ ≤ _ := by gcongr; exact le_of_not_ge hra
  let D := C / a ^ 2 * (∫ u, g u ∂μ)
  have hD : 0 ≤ D := by
    dsimp [D]
    exact mul_nonneg (by positivity) (integral_nonneg hg₀)
  let δ := ε / (2 * (D + 1))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  refine ⟨δ, hδ, fun s hs hsδ K hKi hMass hK => ?_⟩
  have hfar : (∫ u in nearᶜ, K u * g u ∂μ) ≤ s * D := by
    have hi := integrable_kernel_mul hC hs hK hKi hg
    calc
      _ ≤ ∫ u in nearᶜ, (C * s / a ^ 2) * g u ∂μ := by
        apply setIntegral_mono_on hi.integrableOn (hg.const_mul _).integrableOn
          measurableSet_closedBall.compl
        intro u hu
        have hdu : a ≤ dist u 0 := le_of_lt (lt_of_not_ge (fun h => hu (mem_closedBall.mpr h)))
        exact mul_le_mul_of_nonneg_right
          (kernel_le_of_radius hC hs hK a ha u (by linarith)) (hg₀ u)
      _ = (C * s / a ^ 2) * (∫ u in nearᶜ, g u ∂μ) := integral_const_mul _ _
      _ ≤ (C * s / a ^ 2) * (∫ u, g u ∂μ) :=
        mul_le_mul_of_nonneg_left (setIntegral_le_integral hg (Eventually.of_forall hg₀)) (by positivity)
      _ = _ := by dsimp [D]; ring
  have hfar' : s * D < ε / 2 := by
    have he : δ * (2 * (D + 1)) = ε := by dsimp [δ]; field_simp
    have hmul := mul_le_mul_of_nonneg_right hsδ.le hD
    nlinarith
  have hnear' : (∫ u in near, K u * g u ∂μ) ≤ 10 * C * η := by
    have he : (∫ u, K u * g₀ u ∂μ) = ∫ u in near, K u * g u ∂μ := by
      simp only [g₀, ← indicator_mul_right near K g]
      exact integral_indicator (show MeasurableSet near from measurableSet_closedBall)
    rw [← he]
    exact integral_kernel_mul_le hC hs hK hKi hg₀i hg₀pos hη.le hnear
  calc
    _ ≤ ∫ u, K u * g u ∂μ := norm_convolution_sub_le hC hs hK hKi hMass f hf x L
    _ = (∫ u in near, K u * g u ∂μ) + (∫ u in nearᶜ, K u * g u ∂μ) :=
      (integral_add_compl measurableSet_closedBall (integrable_kernel_mul hC hs hK hKi hg)).symm
    _ < ε := by linarith

private lemma fejerKernel_re_integrable (N : ℕ) :
    Integrable (fun u => (fejerKernel N u).re) μ :=
  (P102.Periodic.fejerKernel_integrable 1 N).re

private lemma fejer_cesaro_eq_real_convolution (f : UnitCircle → ℂ) (hf : Integrable f μ)
    (N : ℕ) (x : UnitCircle) :
    (N + 1 : ℂ)⁻¹ * (∑ j ∈ Finset.range (N + 1), partialSum j f x) =
      P102.Periodic.Expected.convolution 1 f (fun u => ((fejerKernel N u).re : ℂ)) x := by
  have hcast : (fun u => ((fejerKernel N u).re : ℂ)) = fejerKernel N := by
    funext u
    apply Complex.ext
    · simp
    · simpa using (fejerKernel_nonnegative N u).1.symm
  rw [hcast]
  exact (fejer_cesaro_eq_convolution f hf N x).2

theorem circleSummation_maximal_bound : CircleKernelDominationSpec.CircleSummationMaximalBound := by
  obtain ⟨B, hB, hbound⟩ := circleKernel_maximal_bound
  obtain ⟨Cf, hCf, hF⟩ := fejerKernel_envelope
  obtain ⟨Cp, hCp, hP⟩ := poissonKernel_envelope
  refine ⟨B * max Cf Cp, mul_pos hB (hCf.trans_le (le_max_left ..)), fun f hf x => ⟨?_, ?_⟩⟩
  · refine iSup_le fun N => ?_
    change ENNReal.ofReal ‖(N + 1 : ℂ)⁻¹ * ∑ j ∈ Finset.range (N + 1), partialSum j f x‖ ≤
      ENNReal.ofReal (B * max Cf Cp) * circleMaximal f x
    rw [fejer_cesaro_eq_real_convolution f hf N x]
    exact (hbound Cf _ hCf.le (by positivity) _ (fejerKernel_re_integrable N) (hF N) f hf x).trans
      (mul_le_mul_of_nonneg_right
        (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (le_max_left ..) hB.le)) zero_le)
  · refine iSup_le fun r => ?_
    change ENNReal.ofReal ‖abelMean r.1 f x‖ ≤ ENNReal.ofReal (B * max Cf Cp) * circleMaximal f x
    rw [(abelMean_eq_convolution r.1 r.2.1 r.2.2 f hf x).2]
    exact (hbound Cp _ hCp.le (sub_pos.mpr r.2.2) _ (poissonKernel_mass r.1 r.2.1 r.2.2).1
      (hP r.1 r.2.1 r.2.2) f hf x).trans
      (mul_le_mul_of_nonneg_right
        (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (le_max_right ..) hB.le)) zero_le)

theorem fejer_lebesgue_recovery : CircleKernelDominationSpec.FejerLebesgueRecovery := by
  intro f hf x L hx
  obtain ⟨C, hC, hF⟩ := fejerKernel_envelope
  have hs : Tendsto (fun N : ℕ => (N + 1 : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨δ, hδ, hrec⟩ := circleKernel_lebesgue_recovery C hC.le f hf x L hx ε hε
  filter_upwards [hs.eventually (eventually_lt_nhds hδ)] with N hN
  change dist ((N + 1 : ℂ)⁻¹ * ∑ j ∈ Finset.range (N + 1), partialSum j f x) L < ε
  rw [dist_eq_norm, fejer_cesaro_eq_real_convolution f hf N x]
  exact hrec _ (by positivity) hN _ (fejerKernel_re_integrable N)
    (P102.Periodic.fejerKernel_re_mass 1 N) (hF N)

private lemma convolution_add_eq_shift (f k : UnitCircle → ℂ) (x h : UnitCircle) :
    P102.Periodic.Expected.convolution 1 f k (x + h) =
      P102.Periodic.Expected.convolution 1 f (fun u => k (u + h)) x := by
  change (∫ u, f (x + h - u) * k u ∂μ) = ∫ u, f (x - u) * k (u + h) ∂μ
  simpa only [add_sub_add_right_eq_sub] using
    ((measurePreserving_add_right μ h).integral_comp (MeasurableEquiv.addRight h).measurableEmbedding
      (fun u => f (x + h - u) * k u)).symm

theorem abel_nontangential_recovery : CircleKernelDominationSpec.AbelNontangentialRecovery := by
  intro A hA f hf x L hx ε hε
  obtain ⟨C, hC, hP⟩ := poissonKernel_shifted_envelope A hA
  obtain ⟨δ, hδ, hrec⟩ := circleKernel_lebesgue_recovery C hC.le f hf x L hx ε hε
  have htrend : Tendsto (fun r : ℝ => 1 - r) (𝓝[<] 1) (𝓝 0) := by
    simpa using (tendsto_const_nhds.sub (tendsto_id.mono_left nhdsWithin_le_nhds) :
      Tendsto (fun r : ℝ => 1 - r) (𝓝[<] 1) (𝓝 (1 - 1)))
  have habove : ∀ᶠ r : ℝ in 𝓝[<] 1, 0 < r :=
    (eventually_gt_nhds (by norm_num : (0 : ℝ) < 1)).filter_mono nhdsWithin_le_nhds
  have hbelow : ∀ᶠ r : ℝ in 𝓝[<] 1, r < 1 := self_mem_nhdsWithin
  filter_upwards [habove, hbelow, htrend.eventually (eventually_lt_nhds hδ)] with r hr hr1 hrδ
  intro h hh
  change ‖abelMean r f (x + h) - L‖ < ε
  rw [(abelMean_eq_convolution r hr.le hr1 f hf (x + h)).2]
  change ‖P102.Periodic.Expected.convolution 1 f (fun u => (poissonKernel r u : ℂ)) (x + h) - L‖ < ε
  rw [convolution_add_eq_shift]
  have hbound := hP r hr.le hr1 (-h) (by simpa [dist_zero_right] using hh)
  obtain ⟨hKi, hMass⟩ := poissonKernel_mass r hr.le hr1
  have hKi' : Integrable (fun u => poissonKernel r (u + h)) μ :=
    ((measurePreserving_add_right μ h).integrable_comp hKi.aestronglyMeasurable).2 hKi
  have hMass' : (∫ u, poissonKernel r (u + h) ∂μ) = 1 :=
    ((measurePreserving_add_right μ h).integral_comp (MeasurableEquiv.addRight h).measurableEmbedding
      (poissonKernel r)).trans hMass
  apply hrec (1 - r) (sub_pos.mpr hr1) hrδ _ hKi' hMass'
  change CircleKernelEnvelope C (1 - r) (fun u => PoissonKernelSpec.poissonKernel r (u + h))
  simpa only [sub_neg_eq_add] using hbound

/-- Radial Abel recovery follows by taking zero displacement in the cone. -/
theorem abel_radial_lebesgue_recovery (f : AddCircle (1 : ℝ) → ℂ) (hf : Integrable f μ)
    (x : AddCircle (1 : ℝ)) (L : ℂ) (hL : CircleLebesgueValue f x L) :
    Tendsto (fun r : ℝ => abelMean r f x) (𝓝[<] 1) (𝓝 L) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hbelow : ∀ᶠ r : ℝ in 𝓝[<] 1, r < 1 := self_mem_nhdsWithin
  filter_upwards [hbelow, abel_nontangential_recovery 1 one_pos f hf x L hL ε hε] with r hr h
  rw [dist_eq_norm]
  change ‖PoissonKernelSpec.abelMean r f x - L‖ < ε
  simpa only [add_zero] using h 0 (by simp [sub_nonneg.mpr hr.le])

end AN06.Fourier
