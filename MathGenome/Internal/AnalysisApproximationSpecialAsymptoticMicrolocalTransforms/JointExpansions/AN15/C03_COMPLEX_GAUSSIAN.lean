import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN15.C03_COMPLEX_GAUSSIAN
open Complex Filter MeasureTheory
open scoped Topology Real
namespace JointExpansions.AN15

private lemma positive_mul_cpow (r : ℝ) (hr : 0 < r) (w a : ℂ) (hw : w ≠ 0) :
    ((r : ℂ) * w) ^ a = (r : ℂ) ^ a * w ^ a := by
  have hr' := ofReal_ne_zero.mpr hr.ne'
  rw [cpow_def_of_ne_zero (mul_ne_zero hr' hw), log_ofReal_mul hr hw,
    ofReal_log hr.le, add_mul, exp_add, cpow_def_of_ne_zero hr', cpow_def_of_ne_zero hw]

private lemma halfPowerDiff (z : ℂ) (hz : z ∈ slitPlane) :
    DifferentiableAt ℂ (fun w : ℂ => w ^ (-(1 / 2) : ℂ)) z :=
  differentiableAt_id.cpow_const hz

theorem gaussianBranch :
  DifferentiableOn ℂ (fun z : ℂ => z ^ (-(1 / 2) : ℂ)) {z | 0 < z.re} ∧
    ∀ r : ℝ, 0 < r → (r : ℂ) ^ (-(1 / 2) : ℂ) = ↑((Real.sqrt r)⁻¹) := by
  constructor
  · intro z hz
    exact (halfPowerDiff z (mem_slitPlane_iff.mpr (.inl hz))).differentiableWithinAt
  · intro r hr
    rw [cpow_neg, Real.sqrt_eq_rpow, ofReal_inv, ofReal_cpow hr.le]
    norm_num

theorem gaussianFourier :
  ∀ (z : ℂ), 0 < z.re → ∀ ξ : ℝ,
    Integrable (fun x : ℝ => exp (-z * x ^ 2 / 2) * exp (I * ξ * x)) ∧
    (∫ x : ℝ, exp (-z * x ^ 2 / 2) * exp (I * ξ * x)) =
      (Real.sqrt (2 * π) : ℂ) * z ^ (-(1 / 2) : ℂ) *
        exp (-(ξ : ℂ) ^ 2 / (2 * z)) := by
  intro z hz ξ
  have hb : 0 < (z / 2).re := by simp [hz]
  have he (x : ℝ) : -z * (x : ℂ) ^ 2 / 2 = -(z / 2) * x ^ 2 := by ring
  constructor
  · simp_rw [he, ← exp_add]
    simpa only [add_zero] using integrable_cexp_quadratic hb (I * ξ) 0
  · simp_rw [he, mul_comm (exp (-(z / 2) * _))]
    rw [fourierIntegral_gaussian hb, show 4 * (z / 2) = 2 * z by ring]
    have hs : z ∈ slitPlane := mem_slitPlane_iff.mpr (.inl hz)
    have hn : z ≠ 0 := by intro e; simp [e] at hz
    have hp : 0 < 2 * π := by positivity
    rw [show (π : ℂ) / (z / 2) = ↑(2 * π : ℝ) * z⁻¹ by push_cast; ring,
      positive_mul_cpow _ hp _ _ (inv_ne_zero hn), inv_cpow _ _ (slitPlane_arg_ne_pi hs),
      cpow_neg, Real.sqrt_eq_rpow, ofReal_cpow hp.le]
    norm_num

theorem gaussianBoundary :
  ∀ h : ℝ, h ≠ 0 → ∀ l : ℝ, 0 < l →
    Tendsto (fun ε : ℝ => ((ε : ℂ) - I * l * h) ^ (-(1 / 2) : ℂ))
      (𝓝[>] 0) (𝓝 (((l * |h|) ^ (-(1 / 2) : ℝ) : ℝ) *
        exp (I * π * Real.sign h / 4))) := by
  intro h hh l hl
  have hs : - (I * l * h) ∈ slitPlane := by
    apply mem_slitPlane_iff.mpr
    right
    simp [hl.ne', hh]
  have ht : Tendsto (fun ε : ℝ => (ε : ℂ) - I * l * h) (𝓝[>] 0) (𝓝 (-(I * l * h))) := by
    simpa only [Pi.sub_def, ofReal_zero, zero_sub] using ((continuous_ofReal.continuousAt (x := (0 : ℝ))).sub
      (continuousAt_const (y := I * l * h))).continuousWithinAt (s := Set.Ioi 0) |>.tendsto
  have hr := mul_pos hl (abs_pos.mpr hh)
  have he : (-(I * l * h)) ^ (-(1 / 2) : ℂ) =
      ((l * |h|) ^ (-(1 / 2) : ℝ) : ℝ) * exp (I * π * Real.sign h / 4) := by
    rw [ofReal_cpow hr.le]
    push_cast
    rcases lt_or_gt_of_ne hh with hn | hp
    · rw [Real.sign_of_neg hn, show -(I * l * h) = ↑(l * |h| : ℝ) * I by
        rw [abs_of_neg hn]; push_cast; ring,
        positive_mul_cpow _ hr _ _ I_ne_zero, cpow_def_of_ne_zero I_ne_zero, log_I]
      push_cast
      ring_nf
    · rw [Real.sign_of_pos hp, show -(I * l * h) = ↑(l * |h| : ℝ) * (-I) by
        rw [abs_of_pos hp]; push_cast; ring,
        positive_mul_cpow _ hr _ _ (neg_ne_zero.mpr I_ne_zero),
        cpow_def_of_ne_zero (neg_ne_zero.mpr I_ne_zero), log_neg_I]
      push_cast
      ring_nf
  rw [← he]
  exact (halfPowerDiff _ hs).continuousAt.tendsto.comp ht

end JointExpansions.AN15
