import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.C03_CLASSICAL_INTERVAL
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.C04_RODRIGUES
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.JacobiValues
import Batteries.Tactic.OpenPrivate

noncomputable section
open Polynomial Polynomial.Chebyshev Real MeasureTheory Set JointExpansions.AN13
namespace JointExpansions.AN14
open private jacobiCompare pairIntegral from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.C04_RODRIGUES

theorem chebyshevTInner : Specs.JointExpansions.AN14.chebyshevTInner := by
  intro i j
  rw [show (∫ x in (-1 : ℝ)..1, (T ℝ i).eval x * (T ℝ j).eval x / √(1 - x^2)) =
      ∫ x, (T ℝ i).eval x * (T ℝ j).eval x ∂measureT by
    rw [integral_measureT]
    simp only [div_eq_mul_inv, Real.sqrt_inv]]
  split
  · subst j
    split
    · subst i
      exact integral_eval_T_real_mul_self_measureT_zero
    · exact integral_T_real_mul_self_measureT_of_ne_zero ‹_›
  · exact integral_eval_T_real_mul_eval_T_real_measureT_of_ne ‹_›

private lemma cosIntegral (k : ℤ) :
    (∫ θ in (0 : ℝ)..π, cos (k * θ)) = if k = 0 then π else 0 := by
  have h : (∫ x, (T ℝ k).eval x ∂measureT) = if k = 0 then π else 0 := by
    split
    · subst k
      exact integral_eval_T_real_measureT_zero
    · exact integral_eval_T_real_measureT_of_ne_zero ‹_›
  rw [integral_measureT_eq_integral_cos] at h
  simpa only [T_real_cos] using h

theorem chebyshevUInner : Specs.JointExpansions.AN14.chebyshevUInner := by
  intro i j
  let f := fun x : ℝ => (U ℝ i).eval x * (U ℝ j).eval x * (1 - x^2)
  trans ∫ x, f x ∂measureT
  · rw [integral_measureT]
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le (by norm_num : (-1:ℝ) ≤ 1)] at hx
    have hx' : 0 ≤ 1 - x^2 := by nlinarith [hx.1, hx.2]
    dsimp [f]
    have he : (1 - x^2) * (√(1 - x^2))⁻¹ = √(1 - x^2) := by
      nth_rw 1 [← Real.sq_sqrt hx']
      by_cases h : √(1 - x^2) = 0
      · simp [h]
      · rw [sq, mul_assoc, mul_inv_cancel₀ h, mul_one]
    rw [Real.sqrt_inv, mul_assoc _ (1 - x^2), he]
  rw [integral_measureT_eq_integral_cos]
  trans ∫ θ in (0 : ℝ)..π,
    (cos (((i : ℤ) - j : ℤ) * θ) - cos (((i : ℤ) + j + 2 : ℤ) * θ)) / 2
  · apply intervalIntegral.integral_congr
    intro θ _
    dsimp [f]
    rw [← Real.sin_sq θ]
    push_cast
    rw [show ((i : ℝ) - j) * θ = (i + 1 : ℝ)*θ - (j + 1 : ℝ)*θ by ring,
      show ((i : ℝ) + j + 2) * θ = (i + 1 : ℝ)*θ + (j + 1 : ℝ)*θ by ring,
      cos_sub, cos_add]
    have hi := U_real_cos θ i
    have hj := U_real_cos θ j
    push_cast at hi hj
    rw [← hi, ← hj]
    ring
  rw [intervalIntegral.integral_div, intervalIntegral.integral_sub
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _), cosIntegral, cosIntegral,
    ite_eq_right (by omega : (i : ℤ) + j + 2 ≠ 0), sub_zero]
  by_cases h : i = j <;> simp [sub_eq_zero, h]

private lemma uPair (i j : ℕ) (h : i < j) :
    polyPair (jacobiMeasure (1/2) (1/2)) (U ℝ i) (U ℝ j) = 0 := by
  have hh : (-1:ℝ) < 1/2 := by norm_num
  have hu := chebyshevUInner i j
  rw [ite_eq_right h.ne] at hu
  rw [pairIntegral hh hh, ← hu]
  simp only [intervalIntegral.integral_of_le (show (-1:ℝ) ≤ 1 by norm_num),
    integral_Ioc_eq_integral_Ioo]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro x hx
  dsimp only
  congr 1
  rw [jacobiWeight, Specs.JointExpansions.AN13.jacobiWeight,
    ite_eq_left (show -1 < x ∧ x < 1 from hx),
    ← Real.mul_rpow (by linarith [hx.2] : 0 ≤ 1-x) (by linarith [hx.1] : 0 ≤ 1+x),
    show (1-x)*(1+x) = 1-x^2 by ring, Real.sqrt_eq_rpow]

theorem jacobiChebyshevU : Specs.JointExpansions.AN14.jacobiChebyshevU := by
  intro n
  have hh : (-1:ℝ) < 1/2 := by norm_num
  let p : Polynomial.Sequence ℝ := ⟨fun k => U ℝ k, degree_U_natCast ℝ⟩
  refine ⟨jacobiCompare hh hh p uPair n, by fun_prop, ?_, ?_⟩
  · intro θ h
    apply (eq_div_iff h).mpr
    simpa only [Int.cast_natCast] using U_real_cos θ n
  · intro j
    rw [zpow_mul, zpow_natCast, ← cos_int_mul_pi]
    rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp (abs_cos_int_mul_pi j) with h|h
    · rw [h, U_eval_one]
      simp
    · rw [h, U_eval_neg_one, Int.cast_negOnePow_natCast]
      simp [mul_comm]

theorem classicalInterval : Specs.JointExpansions.AN14.classicalInterval :=
  ⟨jacobiRodrigues, jacobiLeading, jacobiOrthogonal, jacobiNorm, jacobiEndpoints,
    fun _ => rfl, legendreNorm, fun n => ⟨by simp [degree_T], degree_U_natCast ℝ n⟩,
    jacobiChebyshev, jacobiChebyshevU, chebyshevTInner, chebyshevUInner⟩

end JointExpansions.AN14
