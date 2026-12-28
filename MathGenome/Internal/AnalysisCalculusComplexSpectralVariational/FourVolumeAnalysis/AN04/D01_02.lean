import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN04.CircleMeasure
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN04.MeanComparison
import Mathlib.Analysis.Complex.JensenFormula

open Metric Real MeromorphicOn
namespace FourVolumeAnalysis.AN04.D01_02
open HardySpec

private lemma log_bound {g : ℂ → ℂ} {a : ℂ} {R : ℝ} (hR : 0 < R)
    (hg : AnalyticOnNhd ℂ g (closedBall a |R|)) (ha : g a ≠ 0) :
    log ‖g a‖ ≤ circleAverage (fun z => log ‖g z‖) a R := by
  rw [hg.circleAverage_log_norm hR.ne' ha]
  apply le_add_of_nonneg_left
  apply finsum_nonneg
  intro z
  by_cases hz : z ∈ closedBall a |R|
  · by_cases he : a = z
    · simp [he]
    apply mul_nonneg (mod_cast hg.divisor_nonneg ..)
    apply log_nonneg
    rw [← div_eq_mul_inv, one_le_div (norm_pos_iff.mpr (sub_ne_zero.mpr he))]
    simpa [mem_closedBall, dist_eq_norm', abs_of_pos hR] using hz
  · simp [hz]

private lemma tangent {x p : ℝ} (hx : 0 ≤ x) (hp : 0 < p) :
    (exp 1 * p) * log x ≤ x ^ p := by
  obtain rfl | hx := hx.eq_or_lt
  · simp [zero_rpow hp.ne']
  rw [rpow_def_of_pos hx]
  calc
    _ = exp 1 * (log x * p - 1 + 1) := by ring
    _ ≤ exp 1 * exp (log x * p - 1) :=
      mul_le_mul_of_nonneg_left (add_one_le_exp _) (exp_pos _).le
    _ = _ := by rw [← exp_add]; ring_nf


-- The tangent to exp at 1 passes through the origin, so this estimate
-- also works at zeros with Lean's convention log 0 = 0.
private lemma normalized {g : ℂ → ℂ} {a : ℂ} {R p : ℝ} (hp : 0 < p) (hR : 0 < R)
    (hg : AnalyticOnNhd ℂ g (closedBall a |R|)) (ha : ‖g a‖ = exp (1 / p)) :
    ‖g a‖ ^ p ≤ circleAverage (fun z => ‖g z‖ ^ p) a R := by
  have hpos : 0 < ‖g a‖ := ha.symm ▸ exp_pos _
  have hi : CircleIntegrable (fun z => log ‖g z‖) a R :=
    (hg.mono sphere_subset_closedBall).meromorphicOn.circleIntegrable_log_norm
  calc
    _ = (exp 1 * p) * log ‖g a‖ := by
      rw [rpow_def_of_pos hpos, ha, log_exp, div_mul_cancel₀ _ hp.ne']
      field_simp
    _ ≤ (exp 1 * p) * circleAverage (fun z => log ‖g z‖) a R :=
      mul_le_mul_of_nonneg_left (log_bound hR hg (norm_pos_iff.mp hpos)) (by positivity)
    _ = circleAverage (fun z => (exp 1 * p) • log ‖g z‖) a R :=
      by rw [circleAverage_fun_smul, smul_eq_mul]
    _ ≤ _ := by
      apply circleAverage_mono hi.const_fun_smul
      · exact ((hg.continuousOn.norm.rpow_const (fun _ _ => Or.inr hp.le)).mono
          ((abs_of_pos hR).symm ▸ sphere_subset_closedBall)).circleIntegrable hR.le
      · exact fun z _ => tangent (norm_nonneg _) hp

theorem submean {f : Disk → ℂ} {p : ℝ} (hf : Hardy.holomorphic f) (hp : 0 < p) :
    D12Complex.CircleSubmeanOn disk (fun z => ‖extend f z‖ ^ p) := by
  change DifferentiableOn ℂ (extend f) disk at hf
  refine ⟨isOpen_ball, hf.continuousOn.norm.rpow_const (fun _ _ => Or.inr hp.le), ?_⟩
  intro a R hR hsub
  by_cases ha : extend f a = 0
  · simp only [ha, norm_zero, zero_rpow hp.ne']
    exact circleAverage_nonneg_of_nonneg (fun _ _ => by positivity)
  let b : ℂ := (exp (1 / p) : ℂ) / extend f a
  have hb : b ≠ 0 := div_ne_zero (by exact_mod_cast (exp_pos (1 / p)).ne') ha
  have hg : AnalyticOnNhd ℂ (fun z => b * extend f z) (closedBall a |R|) := by
    rw [abs_of_pos hR]
    exact analyticOnNhd_const.mul ((hf.analyticOnNhd isOpen_ball).mono hsub)
  have he : ‖b * extend f a‖ = exp (1 / p) := by
    unfold b
    rw [div_mul_cancel₀ _ ha, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (exp_pos _)]
  have h := normalized hp hR hg he
  simp only [norm_mul, mul_rpow (norm_nonneg _) (norm_nonneg _)] at h
  simp only [← smul_eq_mul, circleAverage_fun_smul] at h
  exact le_of_mul_le_mul_left h (rpow_pos_of_pos (norm_pos_iff.mpr hb) p)

theorem powerMean_eq_circleAverage (p : ℝ) (f : Disk → ℂ) (r : ℝ) :
    Hardy.powerMean p f r = circleAverage (fun z => ‖extend f z‖ ^ p) 0 r := by
  let F : _root_.Circle → ℝ := fun ζ => ‖extend f (r * (ζ : ℂ))‖ ^ p
  have h := (CircleMeasure.integral_comp F).trans (CircleMeasure.integral_angle F)
  simp only [F, CircleMeasure.coe_circleEquiv, Circle.coe_exp] at h
  rw [circleAverage_def]
  simp only [circleMap, zero_add]
  exact h

theorem monotoneOn_Mp {f : Disk → ℂ} {p : ℝ} (hf : Hardy.holomorphic f) (hp : 0 < p) :
    MonotoneOn (Hardy.Mp p f) (Set.Ico 0 1) := by
  intro r hr R hR h
  change Hardy.powerMean p f r ^ (1 / p) ≤ Hardy.powerMean p f R ^ (1 / p)
  rw [powerMean_eq_circleAverage, powerMean_eq_circleAverage]
  exact rpow_le_rpow (circleAverage_nonneg_of_nonneg (fun _ _ => by positivity))
    (MeanComparison.circleAverage_le (submean hf hp) hr.1 h (closedBall_subset_ball hR.2))
    (by positivity)

end FourVolumeAnalysis.AN04.D01_02
