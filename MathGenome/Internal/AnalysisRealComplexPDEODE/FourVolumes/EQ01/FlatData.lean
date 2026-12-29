import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.FlatData
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

noncomputable section
open scoped ContDiff Topology
open Filter Metric
namespace FourVolumes.EQ01

-- Near zero split the exponent as -1/t - (1-t)/t².
theorem flatData_smooth : ContDiff ℝ ∞ flatData := by
  rw [contDiff_iff_contDiffAt]
  intro t
  by_cases ht : 0 < t
  · have h : ContDiffAt ℝ ∞ (fun x : ℝ => Real.exp (-1 / x^2)) t :=
      by
        have hd : ContDiffAt ℝ ∞ (fun x : ℝ => x^2) t := contDiffAt_id.pow 2
        exact (contDiffAt_const.div hd (by exact pow_ne_zero 2 ht.ne')).exp
    apply h.congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds ht] with x hx
    simp [flatData, hx]
  · have ht1 : t < 1 := by linarith
    have h : ContDiffAt ℝ ∞ (fun x : ℝ => x^2 / (1-x)) t :=
      (contDiffAt_id.pow 2).div (contDiffAt_const.sub contDiffAt_id) (sub_ne_zero.mpr ht1.ne')
    have hg : ContDiff ℝ ∞ expNegInvGlue := expNegInvGlue.contDiff
    apply (hg.contDiffAt.mul (hg.contDiffAt.comp t h)).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds ht1] with x hx
    change flatData x = expNegInvGlue x * expNegInvGlue (x^2 / (1-x))
    by_cases hpos : 0 < x
    · have ha : 0 < 1-x := sub_pos.mpr hx
      have hb : 0 < x^2 / (1-x) := by positivity
      simp only [flatData, ite_eq_left hpos, expNegInvGlue, ite_eq_right hpos.not_ge, ite_eq_right hb.not_ge,
        ← Real.exp_add]
      congr 1
      field_simp
      ring
    · simp [flatData, hpos, expNegInvGlue.zero_of_nonpos (le_of_not_gt hpos)]

theorem flatData_flat (j : ℕ) (t : ℝ) (ht : t ≤ 0) : iteratedDeriv j flatData t = 0 := by
  have h : Set.EqOn (iteratedDeriv j flatData) (fun _ => 0) (Set.Iio 0) := by
    intro x hx
    have he : flatData =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [gt_mem_nhds (show x < 0 from hx)] with y hy
      simp [flatData, hy.not_gt]
    simp [he.iteratedDeriv_eq j]
  have hc := h.closure (flatData_smooth.continuous_iteratedDeriv j (by simp)) continuous_const
  rw [closure_Iio] at hc
  exact hc ht

theorem flatData_bounded (t : ℝ) : |flatData t| ≤ 1 := by
  unfold flatData
  split
  · rw [abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg (by norm_num) (sq_nonneg _)
  · simp

private def extF (z : ℂ) := Complex.exp (-1 / z^2)

private lemma analytic_extF {z : ℂ} (hz : z ≠ 0) : AnalyticAt ℂ extF z := by
  unfold extF
  exact (analyticAt_const.div (analyticAt_id.pow 2) (pow_ne_zero _ hz)).cexp

private lemma restrict_extF (j : ℕ) (t : ℝ) (ht : 0 < t) :
    iteratedDeriv j flatData t = (iteratedDeriv j extF t).re := by
  induction j generalizing t with
  | zero => simp [flatData, ht, extF, ← Complex.ofReal_exp, ← Complex.ofReal_div,
      ← Complex.ofReal_pow, ← Complex.ofReal_one, ← Complex.ofReal_neg]
  | succ j ih =>
    have ha : AnalyticAt ℂ (iteratedDeriv j extF) t := by
      clear ih
      induction j with
      | zero => simpa using analytic_extF (Complex.ofReal_ne_zero.mpr ht.ne')
      | succ n hn => rw [iteratedDeriv_succ]; exact hn.deriv
    have he : iteratedDeriv j flatData =ᶠ[𝓝 t] fun x : ℝ => (iteratedDeriv j extF x).re := by
      filter_upwards [lt_mem_nhds ht] with x hx using ih x hx
    rw [iteratedDeriv_succ, iteratedDeriv_succ, he.deriv_eq]
    exact ha.differentiableAt.hasDerivAt.real_of_complex.deriv

private lemma disk_re {t : ℝ} (_ht : 0 < t) {z : ℂ} (hz : ‖z - t‖ ≤ t/4) :
    3*t/4 ≤ z.re := by
  have h := (abs_le.mp ((Complex.abs_re_le_norm _).trans hz)).1
  simp only [Complex.sub_re, Complex.ofReal_re] at h
  linarith

private lemma disk_bound {t : ℝ} (ht : 0 < t) {z : ℂ} (hz : ‖z - t‖ ≤ t/4) :
    ‖extF z‖ ≤ Real.exp (-1 / (5*t^2)) := by
  have hr := disk_re ht hz
  have hn : z ≠ 0 := by intro e; simp [e] at hr; linarith
  have hi := (Complex.abs_im_le_norm _).trans hz
  simp only [Complex.sub_im, Complex.ofReal_im, sub_zero] at hi
  have hu : ‖z‖ ≤ 5*t/4 := by
    have h := norm_sub_norm_le z (t : ℂ)
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht] at h
    linarith
  have hl : t^2/2 ≤ (z^2).re := by
    rw [sq z, Complex.mul_re]
    nlinarith [pow_le_pow_left₀ (by positivity) hr 2, sq_abs z.im,
      pow_le_pow_left₀ (abs_nonneg _) hi 2]
  rw [extF, Complex.norm_exp, Real.exp_le_exp, neg_div, one_div, Complex.neg_re,
      Complex.inv_re, Complex.normSq_eq_norm_sq, norm_pow, neg_div, neg_le_neg_iff]
  have hp : 0 < ‖z‖ := norm_pos_iff.mpr hn
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [pow_le_pow_left₀ hp.le hu 4, mul_le_mul_of_nonneg_right hl (sq_nonneg t),
    show 0 ≤ t^4 by positivity]

theorem flatData_cauchy (j : ℕ) (t : ℝ) (ht : 0 < t) :
    |iteratedDeriv j flatData t| ≤ (j.factorial : ℝ) * (4 / t)^j * Real.exp (-1 / (5*t^2)) := by
  have hd : DiffContOnCl ℂ extF (ball (t : ℂ) (t/4)) := by
    apply DifferentiableOn.diffContOnCl
    intro z hz
    have hr := disk_re ht (mem_closedBall_iff_norm.mp (closure_ball_subset_closedBall hz))
    apply (analytic_extF _).differentiableAt.differentiableWithinAt
    intro e
    simp [e] at hr
    linarith
  rw [restrict_extF j t ht]
  refine (Complex.abs_re_le_norm _).trans ?_
  refine (Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le j
    (by positivity) hd (fun z hz => disk_bound ht (mem_sphere_iff_norm.mp hz).le)).trans_eq ?_
  rw [div_eq_mul_inv _ ((t/4)^j), ← inv_pow, inv_div]
  ring

-- Bound the square by retaining the j-th term of exp(x), x = 1/(5t²).
private lemma factorial_bound (j : ℕ) (t : ℝ) (ht : 0 < t) :
    (j.factorial : ℝ) * (4 / t)^j * Real.exp (-1 / (5*t^2)) ≤
      (Real.sqrt 80)^j * (j.factorial : ℝ) ^ (3 / 2 : ℝ) := by
  let x := 1 / (5*t^2)
  have hx : 0 ≤ x := by unfold x; positivity
  have hf : 0 < (j.factorial : ℝ) := by positivity
  have h : x^j * Real.exp (-x)^2 ≤ (j.factorial : ℝ) := by
    have he := Real.pow_div_factorial_le_exp x hx j
    calc
      _ ≤ x^j * Real.exp (-x) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [sq]
        exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.exp_le_one_iff.mpr (by linarith))
      _ ≤ _ := by
        rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _), mul_comm]
        exact (div_le_iff₀ hf).mp he
  have heq : (4/t)^2 = 80*x := by unfold x; ring
  have hr : ((j.factorial : ℝ) ^ (3 / 2 : ℝ))^2 = (j.factorial : ℝ)^3 := by
    rw [← Real.rpow_mul_natCast hf.le]
    norm_num
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, mul_pow, pow_right_comm (4/t), heq, mul_pow, mul_pow, hr,
    pow_right_comm (Real.sqrt 80), Real.sq_sqrt (by norm_num), neg_div]
  change (j.factorial : ℝ)^2 * (80^j * x^j) * Real.exp (-x)^2 ≤ _
  calc
    _ = 80^j * (j.factorial : ℝ)^2 * (x^j * Real.exp (-x)^2) := by ring
    _ ≤ 80^j * (j.factorial : ℝ)^2 * j.factorial :=
      mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by ring

theorem flatData_gevrey : ∃ C : ℝ, 0 < C ∧ ∀ (j : ℕ) (t : ℝ),
    |iteratedDeriv j flatData t| ≤ C^j * (j.factorial : ℝ) ^ (3 / 2 : ℝ) := by
  refine ⟨Real.sqrt 80, by positivity, ?_⟩
  intro j t
  rcases le_or_gt t 0 with ht | ht
  · rw [flatData_flat j t ht, abs_zero]
    positivity
  · exact (flatData_cauchy j t ht).trans (factorial_bound j t ht)

end FourVolumes.EQ01
