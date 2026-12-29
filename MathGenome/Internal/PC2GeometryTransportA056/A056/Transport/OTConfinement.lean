import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTConfinement
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTMoments
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

open MeasureTheory Real
open scoped ENNReal
namespace A056.OT
variable {d : ℕ} {K : ℝ} {V : E d → ℝ}

theorem quadraticLowerBound (hK : 0 < K) (hV : Continuous V)
    (hc : ConvexOn ℝ Set.univ (fun x => V x - K / 2 * ‖x‖ ^ 2)) :
    ∃ C : ℝ, ∀ x, K / 4 * ‖x‖ ^ 2 - C ≤ V x := by
  let φ := fun x => V x - K / 2 * ‖x‖ ^ 2
  have hφ : Continuous φ := by unfold φ; fun_prop
  obtain ⟨z, _, hz⟩ := (isCompact_closedBall (0 : E d) 1).exists_isMinOn
    ⟨0, Metric.mem_closedBall_self zero_le_one⟩ hφ.continuousOn
  refine ⟨(φ 0 - φ z)^2 / K - φ z, fun x => ?_⟩
  let r := ‖x‖
  have hr : 0 ≤ r := norm_nonneg _
  have hp : 0 < 1 + r := by positivity
  have hm : (1 / (1+r)) • x ∈ Metric.closedBall (0 : E d) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by positivity : 0 < 1 / (1+r)), div_mul_eq_mul_div]
    exact (div_le_iff₀ hp).mpr (by change 1 * r ≤ _; linarith)
  change ConvexOn ℝ Set.univ φ at hc
  have h := hc.2 (Set.mem_univ x) (Set.mem_univ 0)
    (by positivity : 0 ≤ 1 / (1+r)) (by positivity : 0 ≤ r / (1+r))
    (by rw [← add_div, div_self hp.ne'])
  rw [smul_zero, add_zero, smul_eq_mul, smul_eq_mul, div_mul_eq_mul_div,
    div_mul_eq_mul_div, ← add_div] at h
  have hl := (le_div_iff₀ hp).mp ((hz hm).trans h)
  have hy : (φ 0 - φ z) * r ≤ K / 4 * r ^ 2 + (φ 0 - φ z)^2 / K := by
    rw [← sub_le_iff_le_add', le_div_iff₀ hK]
    nlinarith only [sq_nonneg (K*r/2 - (φ 0 - φ z))]
  change φ z * (1+r) ≤ 1 * (V x - K / 2 * r ^ 2) + r * φ 0 at hl
  change K / 4 * r ^ 2 - _ ≤ _
  linarith only [hl, hy]

private theorem gaussianIntegrable {b : ℝ} (hb : 0 < b) :
    Integrable (fun x : E d => exp (-b * ‖x‖ ^ 2)) (euclideanVolume d) := by
  by_contra hn
  have h := GaussianFourier.integral_rexp_neg_mul_sq_norm (V := E d) hb
  rw [integral_undef hn] at h
  exact (ne_of_gt (by positivity)) h.symm

private theorem shiftedIntegrable {C : ℝ} (hK : 0 < K) (hV : Continuous V)
    (hl : ∀ x, K / 4 * ‖x‖ ^ 2 - C ≤ V x) :
    Integrable (fun x => exp (-V x) * (V x + C)) (euclideanVolume d) := by
  refine ((gaussianIntegrable (d := d) (b := K / 8) (by positivity)).const_mul
    (2 * exp C)).mono_nonneg (by exact (show Continuous
      (fun x => exp (-V x) * (V x + C)) by fun_prop).aestronglyMeasurable) ?_ ?_
  · apply Filter.Eventually.of_forall
    intro x
    have hx : 0 ≤ V x + C := by
      linarith [hl x, show 0 ≤ K / 4 * ‖x‖ ^ 2 by positivity]
    exact mul_nonneg (exp_pos _).le hx
  apply Filter.Eventually.of_forall
  intro x
  calc
    exp (-V x) * (V x + C) ≤ exp (-V x) * (2 * exp ((V x + C) / 2)) :=
      mul_le_mul_of_nonneg_left (by linarith [add_one_le_exp ((V x + C) / 2)]) (exp_pos _).le
    _ = 2 * exp (-V x + (V x + C) / 2) := by rw [exp_add]; ring
    _ ≤ 2 * exp (C + -(K / 8) * ‖x‖ ^ 2) :=
      mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith [hl x])) (by norm_num)
    _ = _ := by rw [exp_add, ← mul_assoc]

theorem confinement : Spec.confinement := by
  unfold Spec.confinement
  intro d _ K hK V hV hc
  obtain ⟨C, hl⟩ := quadraticLowerBound hK hV hc
  have he : Continuous (fun x => exp (-V x)) := by fun_prop
  have hi : Integrable (fun x => exp (-V x)) (euclideanVolume d) := by
    refine ((gaussianIntegrable (d := d) (b := K / 4) (by positivity)).const_mul
      (exp C)).mono_nonneg he.aestronglyMeasurable
      (Filter.Eventually.of_forall fun _ => (exp_pos _).le) ?_
    apply Filter.Eventually.of_forall
    intro x
    change exp (-V x) ≤ exp C * exp (-(K / 4) * ‖x‖ ^ 2)
    rw [← exp_add, exp_le_exp]
    linarith [hl x]
  have h₀ : 0 < gibbsMass V := by
    unfold gibbsMass
    rw [← ofReal_integral_eq_lintegral_ofReal hi
      (Filter.Eventually.of_forall fun _ => (exp_pos _).le)]
    exact ENNReal.ofReal_pos.mpr (integral_pos_of_integrable_nonneg_nonzero
      (x := 0) he hi (fun _ => (exp_pos _).le) (exp_pos _).ne')
  have hf : gibbsMass V < ∞ := hi.lintegral_lt_top
  let γ := gibbsLaw V h₀ hf
  have hu : Integrable (fun x => V x + C) (γ : Measure (E d)) := by
    apply Integrable.smul_measure _ (ENNReal.inv_ne_top.mpr h₀.ne')
    rw [integrable_withDensity_iff_integrable_smul' (by fun_prop) (by simp)]
    simpa only [ENNReal.toReal_ofReal (exp_pos _).le, smul_eq_mul] using
      shiftedIntegrable hK hV hl
  refine ⟨⟨C, hl⟩, h₀, hf, (euclideanMomentIff (by norm_num : (1:ℝ) ≤ 2) γ).mpr ?_, ?_⟩
  · simp only [Real.rpow_two]
    refine (hu.div_const (K / 4)).mono_nonneg
      (continuous_norm.pow 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun _ => sq_nonneg _) ?_
    apply Filter.Eventually.of_forall
    intro x
    exact (le_div_iff₀ (by positivity : 0 < K / 4)).mpr (by linarith [hl x])
  · exact (hu.sub (integrable_const C)).congr (Filter.Eventually.of_forall fun x =>
      show V x + C - C = V x from add_sub_cancel_right _ _)

end A056.OT
