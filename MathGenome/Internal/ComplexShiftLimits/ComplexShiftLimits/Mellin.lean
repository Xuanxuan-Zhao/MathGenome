import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Mellin
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

open MeasureTheory Set
open scoped FourierTransform ContDiff Topology

noncomputable section

namespace ComplexShiftLimits

private abbrev twoPi : ℝ := 2 * Real.pi

private theorem twoPi_pos : 0 < twoPi := by unfold twoPi; positivity

private theorem cpow_onLine {x : ℝ} (hx : 0 < x) (σ t : ℝ) :
    (x : ℂ) ^ ((σ : ℂ) + (t : ℂ) * Complex.I) =
      (Real.exp (σ * Real.log x) : ℂ) *
        Complex.exp ((t * Real.log x : ℝ) * Complex.I) := by
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne'),
    ← Complex.ofReal_log hx.le, Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem exp_mellin_integrand (W : ℝ → ℂ) (σ t u : ℝ) :
    Real.exp u • ((Real.exp u : ℂ) ^ (((σ : ℂ) + (t : ℂ) * Complex.I) - 1) •
      W (Real.exp u)) =
    Complex.exp ((t * u : ℝ) * Complex.I) * mellinLogProfile W σ u := by
  have h : ((σ : ℂ) + (t : ℂ) * Complex.I) - 1 =
      ((σ - 1 : ℝ) : ℂ) + (t : ℂ) * Complex.I := by push_cast; ring
  rw [h, cpow_onLine (Real.exp_pos u), Real.log_exp]
  simp only [Complex.real_smul, smul_eq_mul, mellinLogProfile]
  rw [← mul_assoc, ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]
  rw [show u + (σ - 1) * u = σ * u by ring]
  ring

/-- The library's Mellin transform in the paper's `dx / x` convention. -/
theorem mellin_eq_integral_div (W : ℝ → ℂ) (s : ℂ) :
    mellin W s = ∫ x in Ioi (0 : ℝ), W x * (x : ℂ) ^ s / (x : ℂ) := by
  unfold mellin
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x hx
  change 0 < x at hx
  change (x : ℂ) ^ (s - 1) • W x = W x * (x : ℂ) ^ s / (x : ℂ)
  rw [smul_eq_mul, Complex.cpow_sub _ _ (Complex.ofReal_ne_zero.mpr hx.ne'),
    Complex.cpow_one, mul_comm, mul_div_assoc]

/-- The Mellin transform is the positive-sign Fourier transform of the log profile
with angular frequency `t`. -/
theorem mellin_eq_fourierInv_log (W : ℝ → ℂ) (σ t : ℝ) :
    mellin W ((σ : ℂ) + (t : ℂ) * Complex.I) =
      𝓕⁻ (mellinLogProfile W σ) (t / twoPi) := by
  rw [mellin, ← integral_comp_exp, Real.fourierInv_eq']
  apply integral_congr_ae
  filter_upwards with u
  rw [exp_mellin_integrand, smul_eq_mul, real_inner_comm, Real.inner_apply]
  congr 3
  apply congrArg Complex.ofReal
  change t * u = twoPi * (t / twoPi * u)
  field_simp [twoPi_pos.ne']

private theorem cpow_inverse_onLine {x : ℝ} (hx : 0 < x) (σ t : ℝ) :
    (x : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * Complex.I)) =
      (Real.exp (-σ * Real.log x) : ℂ) *
        Complex.exp ((-t * Real.log x : ℝ) * Complex.I) := by
  rw [show -((σ : ℂ) + (t : ℂ) * Complex.I) =
    ((-σ : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * Complex.I by push_cast; ring, cpow_onLine hx]

/-- Change variables in Gaussian-based Fourier inversion to recover the Mellin formula. -/
private theorem inversion_of_log_integrable {W : ℝ → ℂ} {σ : ℝ}
    (hc : Continuous (mellinLogProfile W σ))
    (hi : Integrable (mellinLogProfile W σ))
    (hF : Integrable (𝓕 (mellinLogProfile W σ))) :
    MellinSpec.InversionOnLine W σ := by
  have hf : Integrable (𝓕⁻ (mellinLogProfile W σ)) := by
    rw [show 𝓕⁻ (mellinLogProfile W σ) = (fun t ↦ 𝓕 (mellinLogProfile W σ) (-t)) from
      funext (Real.fourierInv_eq_fourier_neg _)]
    simpa only [Function.comp_apply, neg_one_mul] using
      hF.comp_mul_left' (R := -1) (by norm_num)
  have hv : Complex.VerticalIntegrable (mellin W) σ := by
    unfold Complex.VerticalIntegrable
    simp_rw [mellin_eq_fourierInv_log]
    simpa only [div_eq_mul_inv] using hf.comp_mul_right' (inv_ne_zero twoPi_pos.ne')
  refine ⟨fun t ↦ ?_, hv, fun x hx ↦ ⟨?_, ?_⟩⟩
  · unfold MellinConvergent
    apply (integrable_comp_exp _).mp
    simp_rw [exp_mellin_integrand]
    refine hi.bdd_mul (c := 1) ?_ ?_
    · fun_prop
    · filter_upwards with u
      simp [Complex.norm_exp]
  · simp_rw [cpow_inverse_onLine hx]
    simp_rw [mul_assoc]
    apply Integrable.const_mul
    refine hv.bdd_mul (c := 1) ?_ ?_
    · fun_prop
    · filter_upwards with t
      simp [Complex.norm_exp]
  · let g := 𝓕⁻ (mellinLogProfile W σ)
    let K := fun w : ℝ ↦ Complex.exp ((-twoPi * w * Real.log x : ℝ) * Complex.I) * g w
    have hkernel (t : ℝ) :
        Complex.exp ((-t * Real.log x : ℝ) * Complex.I) * g (t / twoPi) =
          K (t * twoPi⁻¹) := by
      simp only [K, div_eq_mul_inv]
      congr 3
      field_simp [twoPi_pos.ne']
    have hfour : (∫ w : ℝ, K w) =
          mellinLogProfile W σ (Real.log x) := by
      rw [← congrFun (hc.fourier_fourierInv_eq hi hF) (Real.log x), Real.fourier_real_eq_integral_exp_smul]
      simp only [K, g, smul_eq_mul, twoPi, neg_mul]
    unfold mellinInv
    simp_rw [mellin_eq_fourierInv_log, cpow_inverse_onLine hx, smul_eq_mul, mul_assoc]
    change (1 / twoPi) • (∫ t : ℝ, (Real.exp (-σ * Real.log x) : ℂ) *
      (Complex.exp ((-t * Real.log x : ℝ) * Complex.I) * g (t / twoPi))) = W x
    rw [integral_const_mul]
    simp_rw [hkernel]
    rw [Measure.integral_comp_inv_mul_right, abs_of_pos twoPi_pos, hfour, mul_smul_comm,
      smul_smul, one_div, inv_mul_cancel₀ twoPi_pos.ne', one_smul]
    simp only [mellinLogProfile, Real.exp_log hx, ← mul_assoc,
      ← Complex.ofReal_mul, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero,
      Complex.ofReal_one, one_mul]


private theorem logProfile_joint_smooth {W : ℝ → ℂ} (hW : ContDiffOn ℝ ∞ W (Ioi 0)) :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ mellinLogProfile W p.1 p.2) := by
  have hcomp : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ W (Real.exp p.2)) :=
    contDiffOn_univ.mp
      (hW.comp (Real.contDiff_exp.comp contDiff_snd).contDiffOn
        (fun p _ ↦ Real.exp_pos p.2))
  change ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦
    (Real.exp (p.1 * p.2) : ℂ) * W (Real.exp p.2))
  have he : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ Real.exp (p.1 * p.2)) :=
    Real.contDiff_exp.comp (contDiff_fst.mul contDiff_snd)
  exact (Complex.ofRealCLM.contDiff.comp he).mul hcomp

private theorem logProfile_smooth {W : ℝ → ℂ} (hW : ContDiffOn ℝ ∞ W (Ioi 0)) (σ : ℝ) :
    ContDiff ℝ ∞ (mellinLogProfile W σ) :=
  (logProfile_joint_smooth hW).comp (contDiff_const.prodMk contDiff_id)

private theorem smooth_joint_iteratedDeriv {F : ℝ × ℝ → ℂ} (hF : ContDiff ℝ ∞ F)
    (n : ℕ) : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ iteratedDeriv n (fun y ↦ F (p.1, y)) p.2) := by
  induction n with
  | zero => simpa using hF
  | succ n ih =>
    let D := fun p : ℝ × ℝ ↦ iteratedDeriv n (fun y ↦ F (p.1, y)) p.2
    have hD : ContDiff ℝ ∞ D := ih
    have hs : ContDiff ℝ ∞ (fun p ↦ fderiv ℝ D p (0, 1)) :=
      (hD.fderiv_right (by simp)).clm_apply contDiff_const
    convert hs using 1
    ext p
    rw [iteratedDeriv_succ]
    have hcurve : HasDerivAt (fun y : ℝ ↦ (p.1, y)) (0, 1) p.2 :=
      (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
    exact ((hD.differentiable (by simp) p).hasFDerivAt.comp_hasDerivAt p.2 hcurve).deriv

private theorem iteratedDeriv_tsupport {f : ℝ → ℂ} (n : ℕ) :
    tsupport (iteratedDeriv n f) ⊆ tsupport f := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ]
    exact tsupport_deriv_subset.trans ih

private theorem logProfile_support {W : ℝ → ℂ} {a b : ℝ} (ha : 0 < a)
    (hs : Function.support ((Ioi (0 : ℝ)).indicator W) ⊆ Icc a b)
    (σ : ℝ) : tsupport (mellinLogProfile W σ) ⊆ Icc (Real.log a) (Real.log b) := by
  apply closure_minimal _ isClosed_Icc
  intro u hu
  have hn : W (Real.exp u) ≠ 0 := fun h ↦ hu (by simp [mellinLogProfile, h])
  have hmem : Real.exp u ∈ Icc a b := hs (by simpa [Real.exp_pos u] using hn)
  exact ⟨by simpa using Real.log_le_log ha hmem.1,
    by simpa using Real.log_le_log (Real.exp_pos u) hmem.2⟩

private theorem integrable_and_bound_of_compact_interval {f : ℝ → ℂ} (hc : Continuous f)
    {c d B : ℝ} (hs : Function.support f ⊆ Icc c d)
    (hb : ∀ x ∈ Icc c d, ‖f x‖ ≤ B) :
    Integrable f ∧ (∫ x, ‖f x‖) ≤ ∫ x : ℝ, (Icc c d).indicator (fun _ ↦ B) x := by
  let bound : ℝ → ℝ := (Icc c d).indicator (fun _ ↦ B)
  have hi : Integrable bound := by
    rw [integrable_indicator_iff measurableSet_Icc]
    exact integrableOn_const (ne_of_lt isCompact_Icc.measure_lt_top)
  have hle : ∀ x, ‖f x‖ ≤ bound x := by
    intro x
    by_cases hx : x ∈ Icc c d
    · simpa [bound, hx] using hb x hx
    · have hz : f x = 0 := by by_contra h; exact hx (hs h)
      simp [bound, hx, hz]
  have hf := hi.mono' hc.aestronglyMeasurable (ae_of_all _ hle)
  exact ⟨hf, integral_mono hf.norm hi hle⟩

/-- A common compact support and joint continuity give uniform derivative L¹ bounds. -/
private theorem compact_log_derivatives {W : ℝ → ℂ} (hW : IsSmoothMellinWeight W)
    (a b : ℝ) (n : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ σ ∈ Icc a b,
      Integrable (iteratedDeriv n (mellinLogProfile W σ)) ∧
        (∫ u, ‖iteratedDeriv n (mellinLogProfile W σ) u‖) ≤ B := by
  obtain ⟨hc, c, d, hpos, hs⟩ := hW
  let J := Icc (Real.log c) (Real.log d)
  let D := fun p : ℝ × ℝ ↦ iteratedDeriv n (mellinLogProfile W p.1) p.2
  have hD : Continuous D := (smooth_joint_iteratedDeriv (logProfile_joint_smooth hc) n).continuous
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod (isCompact_Icc :
    IsCompact J)).exists_bound_of_continuousOn (s := Icc a b ×ˢ J) hD.continuousOn
  let B := ∫ x : ℝ, J.indicator (fun _ ↦ max M 0) x
  refine ⟨B, integral_nonneg (fun x ↦ indicator_nonneg (fun _ _ ↦ le_max_right _ _) x), ?_⟩
  intro σ hσ
  exact integrable_and_bound_of_compact_interval
    ((logProfile_smooth hc σ).continuous_iteratedDeriv n (by simp))
    (subset_closure.trans ((iteratedDeriv_tsupport n).trans (logProfile_support hpos hs σ)))
    (fun x hx ↦ (hM (σ, x) ⟨hσ, hx⟩).trans (le_max_left _ _))

private theorem integrable_fourier_of_log_derivatives {f : ℝ → ℂ}
    (hc : ContDiff ℝ ∞ f) (hi : ∀ k : ℕ, Integrable (iteratedDeriv k f)) :
    Integrable (𝓕 f) := by
  have h0 : Integrable f := by simpa using hi 0
  let C := (∫ x, ‖f x‖) + (4 * Real.pi ^ 2)⁻¹ * ∫ x, ‖iteratedDeriv 2 f x‖
  refine (integrable_inv_one_add_sq.const_mul C).mono'
    (VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ h0).aestronglyMeasurable ?_
  filter_upwards with u
  change ‖𝓕 f u‖ ≤ C * (1 + u ^ 2)⁻¹
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]
  exact Real.one_add_sq_mul_norm_fourier_le (hc.of_le (by simp)) (fun k _ ↦ hi k) u

private theorem scaled_fourier_decay {f : ℝ → ℂ} {A : ℕ} {B₀ B₁ : ℝ}
    (hc : ContDiff ℝ ∞ f) (hi : ∀ k : ℕ, Integrable (iteratedDeriv k f))
    (h₀ : (∫ u, ‖f u‖) ≤ B₀)
    (h₁ : (∫ u, ‖iteratedDeriv A f u‖) ≤ B₁) (t : ℝ) :
    ‖𝓕⁻ f (t / twoPi)‖ ≤
      (2 * max 1 twoPi) ^ A * (B₀ + (twoPi ^ A)⁻¹ * B₁) / (1 + |t|) ^ A := by
  rw [Real.fourierInv_eq_fourier_neg, le_div_iff₀ (by positivity)]
  let u := -(t / twoPi)
  have he : |t| = twoPi * |u| := by
    simp [u, abs_div, mul_div_cancel₀, mul_comm]
  have hbase : 1 + |t| ≤ (2 * max 1 twoPi) * max 1 |u| := by
    have hfirst : (1 : ℝ) ≤ max 1 twoPi * max 1 |u| :=
      one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _)
    have hsecond : |t| ≤ max 1 twoPi * max 1 |u| := by
      rw [he]
      gcongr <;> exact le_max_right _ _
    linarith
  have hp : (max 1 |u|) ^ A ≤ 1 + |u| ^ A := by
    rcases le_total 1 |u| with h | h
    · rw [max_eq_right h]; linarith
    · rw [max_eq_left h, one_pow]; exact le_add_of_nonneg_right (by positivity)
  calc
    ‖𝓕 f u‖ * (1 + |t|) ^ A ≤ ‖𝓕 f u‖ * ((2 * max 1 twoPi) * max 1 |u|) ^ A := by
      gcongr
    _ ≤ (2 * max 1 twoPi) ^ A * ((1 + |u| ^ A) * ‖𝓕 f u‖) := by
      rw [mul_pow]
      calc
        _ = (2 * max 1 twoPi) ^ A * ((max 1 |u|) ^ A * ‖𝓕 f u‖) := by ring
        _ ≤ _ := by gcongr
    _ ≤ _ := by
      gcongr
      exact (Real.one_add_pow_mul_norm_fourier_le (hc.of_le (by simp))
        (fun k _ ↦ hi k) u).trans
          (add_le_add h₀ (mul_le_mul_of_nonneg_left h₁ (by positivity)))

theorem smoothWeightInversion : MellinSpec.smoothWeightInversion := by
  intro W hW σ
  have hi (k : ℕ) : Integrable (iteratedDeriv k (mellinLogProfile W σ)) := by
    obtain ⟨_, _, h⟩ := compact_log_derivatives hW σ σ k
    exact (h σ ⟨le_rfl, le_rfl⟩).1
  have hc := logProfile_smooth hW.1 σ
  exact inversion_of_log_integrable hc.continuous (by simpa using hi 0)
    (integrable_fourier_of_log_derivatives hc hi)

theorem smoothWeightDecay : MellinSpec.smoothWeightDecay := by
  intro W hW a b A
  obtain ⟨B₀, hB₀, H₀⟩ := compact_log_derivatives hW a b 0
  obtain ⟨B₁, hB₁, H₁⟩ := compact_log_derivatives hW a b A
  refine ⟨(2 * max 1 twoPi) ^ A * (B₀ + (twoPi ^ A)⁻¹ * B₁), by positivity, ?_⟩
  intro σ hσ t
  rw [mellin_eq_fourierInv_log]
  apply scaled_fourier_decay (logProfile_smooth hW.1 σ) _ (by simpa using (H₀ σ hσ).2)
    (H₁ σ hσ).2
  intro k
  obtain ⟨_, _, H⟩ := compact_log_derivatives hW a b k
  exact (H σ hσ).1

private theorem deriv_logProfile {W : ℝ → ℂ} (hW : Differentiable ℝ W) (r : ℝ) :
    deriv (mellinLogProfile W r) =
      r • mellinLogProfile W r + mellinLogProfile (deriv W) (r + 1) := by
  funext u
  have h₁ : HasDerivAt (fun y ↦ (Real.exp (r * y) : ℂ)) (↑(Real.exp (r * u) * r)) u := by
    simpa only [Function.comp_apply, id_eq, mul_one] using
      ((Real.hasDerivAt_exp (r * u)).comp u ((hasDerivAt_id u).const_mul r)).ofReal_comp
  have h₂ : HasDerivAt (fun y ↦ W (Real.exp y)) (Real.exp u • deriv W (Real.exp u)) u :=
    (hW (Real.exp u)).hasDerivAt.scomp u (Real.hasDerivAt_exp u)
  change deriv (fun y ↦ (Real.exp (r * y) : ℂ) * W (Real.exp y)) u = _
  rw [show deriv (fun y ↦ (Real.exp (r * y) : ℂ) * W (Real.exp y)) u = _ from
    (h₁.mul h₂).deriv]
  simp only [Pi.add_apply, Pi.smul_apply, mellinLogProfile, Complex.real_smul,
    Complex.ofReal_mul, add_mul, one_mul, Real.exp_add]
  ring

private theorem deriv_support_endpoint {W : ℝ → ℂ}
    (hs : Function.support W ⊆ Icc 0 1) : Function.support (deriv W) ⊆ Icc 0 1 :=
  support_deriv_subset.trans (closure_minimal hs isClosed_Icc)

/-- Every derivative vanishes for positive log coordinates and has an exponential
majorant on the negative half-line. The derivative recurrence raises the slope
in the term that differentiates the original weight. -/
private theorem endpoint_derivative_envelope {W : ℝ → ℂ} (hW : ContDiff ℝ ∞ W)
    (hs : Function.support W ⊆ Icc 0 1) {r : ℝ} (hr : 1 ≤ r) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ u : ℝ, ‖iteratedDeriv n (mellinLogProfile W r) u‖ ≤
        (Iic (0 : ℝ)).indicator (fun y ↦ C * Real.exp y) u := by
  induction n generalizing W r with
  | zero =>
    obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
      hW.continuous.continuousOn
    refine ⟨max M 0, le_max_right _ _, fun u ↦ ?_⟩
    by_cases hu : u ≤ 0
    · rw [iteratedDeriv_zero, indicator_of_mem (show u ∈ Iic (0 : ℝ) from hu),
        mellinLogProfile, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (Real.exp_pos _)]
      have hru : r * u ≤ u := by
        have h := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hr) hu
        linarith
      rw [mul_comm (max M 0)]
      exact mul_le_mul (Real.exp_le_exp.mpr hru)
        ((hM _ ⟨(Real.exp_pos u).le, Real.exp_le_one_iff.mpr hu⟩).trans (le_max_left _ _))
        (norm_nonneg _) (Real.exp_pos _).le
    · have hz : W (Real.exp u) = 0 := by
        by_contra hn
        exact hu (Real.exp_le_one_iff.mp (hs hn).2)
      simp [iteratedDeriv_zero, mellinLogProfile, hz, hu]
  | succ n ih =>
    have hW' : ContDiff ℝ ∞ (deriv W) := (contDiff_infty_iff_deriv.mp hW).2
    obtain ⟨C, hC, HC⟩ := ih hW hs hr
    obtain ⟨D, hD, HD⟩ := ih hW' (deriv_support_endpoint hs) (r := r + 1) (by linarith)
    refine ⟨|r| * C + D, by positivity, fun u ↦ ?_⟩
    have hL : ContDiff ℝ n (mellinLogProfile W r) :=
      (logProfile_smooth hW.contDiffOn r).of_le (by simp)
    have hR : ContDiff ℝ n (mellinLogProfile (deriv W) (r + 1)) :=
      (logProfile_smooth hW'.contDiffOn (r + 1)).of_le (by simp)
    have hLs : ContDiff ℝ n (r • mellinLogProfile W r) := hL.const_smul r
    rw [iteratedDeriv_succ', deriv_logProfile (hW.differentiable (by simp)),
      iteratedDeriv_add hLs.contDiffAt hR.contDiffAt,
      iteratedDeriv_const_smul hL.contDiffAt r]
    apply (norm_add_le _ _).trans
    rw [norm_smul, Real.norm_eq_abs]
    apply (add_le_add (mul_le_mul_of_nonneg_left (HC u) (abs_nonneg r)) (HD u)).trans
    by_cases hu : u ≤ 0
    · simp only [indicator_of_mem (show u ∈ Iic (0 : ℝ) from hu)]
      ring_nf
      exact le_rfl
    · simp [hu]

private theorem endpoint_log_derivatives_integrable {W : ℝ → ℂ}
    (hW : ContDiff ℝ ∞ W) (hs : Function.support W ⊆ Icc 0 1) (n : ℕ) :
    Integrable (iteratedDeriv n (mellinLogProfile W 1)) := by
  obtain ⟨C, _, hC⟩ := endpoint_derivative_envelope hW hs le_rfl n
  have hi := (integrable_indicator_iff measurableSet_Iic).mpr
    ((integrableOn_exp_Iic 0).const_mul C)
  exact hi.mono' ((logProfile_smooth hW.contDiffOn 1).continuous_iteratedDeriv n
    (by simp)).aestronglyMeasurable (ae_of_all _ hC)

theorem endpointLogSchwartz : MellinSpec.endpointLogSchwartz := by
  intro W hW hs
  refine ⟨logProfile_smooth hW.contDiffOn 1, fun k n ↦ ?_⟩
  obtain ⟨C, hC, HC⟩ := endpoint_derivative_envelope hW hs le_rfl n
  refine ⟨C * (k.factorial : ℝ), fun u ↦ ?_⟩
  apply (mul_le_mul_of_nonneg_left (HC u) (by positivity)).trans
  by_cases hu : u ≤ 0
  · rw [indicator_of_mem (show u ∈ Iic (0 : ℝ) from hu), Real.norm_eq_abs, abs_of_nonpos hu]
    have h := (div_le_iff₀ (by positivity : 0 < (k.factorial : ℝ))).mp
      (Real.pow_div_factorial_le_exp (-u) (neg_nonneg.mpr hu) k)
    have he : (-u) ^ k * Real.exp u ≤ (k.factorial : ℝ) := by
      rw [← le_div_iff₀ (Real.exp_pos u), div_eq_mul_inv, ← Real.exp_neg]
      exact h.trans_eq (mul_comm _ _)
    calc
      (-u) ^ k * (C * Real.exp u) = C * ((-u) ^ k * Real.exp u) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left he hC
  · simp [hu, mul_nonneg hC (by positivity : 0 ≤ (k.factorial : ℝ))]

theorem endpointInversion : MellinSpec.endpointInversion := by
  intro W hW hs
  have hi := endpoint_log_derivatives_integrable hW hs
  have hc := logProfile_smooth hW.contDiffOn 1
  refine ⟨inversion_of_log_integrable hc.continuous (by simpa using hi 0)
    (integrable_fourier_of_log_derivatives hc hi), fun t ↦ ?_⟩
  simp only [mellin, integral_Icc_eq_integral_Ioc, smul_eq_mul]
  apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
    (fun x hx ↦ hx.1)
  intro x hx
  have hz : W x = 0 := by
    by_contra hn
    exact hx.2 ⟨hx.1, (hs hn).2⟩
  simp [hz]

theorem endpointDecay : MellinSpec.endpointDecay := by
  intro W hW hs A
  let f := mellinLogProfile W 1
  let B₀ := ∫ u, ‖f u‖
  let B₁ := ∫ u, ‖iteratedDeriv A f u‖
  have hB₀ : 0 ≤ B₀ := integral_nonneg (fun _ ↦ norm_nonneg _)
  have hB₁ : 0 ≤ B₁ := integral_nonneg (fun _ ↦ norm_nonneg _)
  refine ⟨(2 * max 1 twoPi) ^ A * (B₀ + (twoPi ^ A)⁻¹ * B₁), by positivity, fun t ↦ ?_⟩
  rw [← Complex.ofReal_one, mellin_eq_fourierInv_log]
  exact scaled_fourier_decay (logProfile_smooth hW.contDiffOn 1)
    (endpoint_log_derivatives_integrable hW hs) le_rfl le_rfl t

end ComplexShiftLimits
