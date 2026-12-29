import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN15.InnerLayer

noncomputable section
open Polynomial
namespace JointExpansions.AN15.InnerLayer

private theorem inverse_zero (c : ℝ) : inverse c 0 = 0 := by
  simp [inverse]

theorem inverse_correct : inverseSpec := by
  intro c hc
  refine ⟨inverse_zero c, ?_⟩
  intro Q
  let F := fun i : ℕ => C ((c⁻¹)^i) * (derivative^[i] Q)
  unfold shift inverse
  rw [map_neg, map_sum, mul_neg, neg_sub_neg, Finset.mul_sum, ← Finset.sum_sub_distrib]
  trans ∑ i ∈ Finset.range (Q.natDegree+1), (F i - F (i+1))
  · apply Finset.sum_congr rfl
    intro i _
    unfold F
    rw [derivative_C_mul, Function.iterate_succ_apply', ← mul_assoc, ← map_mul,
      pow_succ', ← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]
  · rw [Finset.sum_range_sub']
    simp [F, iterate_derivative_eq_zero (Nat.lt_succ_self Q.natDegree)]

private theorem primitive_deriv (d : ℝ) (R : ℝ[X]) :
    derivative (primitive d R) = R := by
  rw [primitive, map_add, derivative_C, zero_add, map_sum]
  refine Eq.trans ?_ R.as_sum_range_C_mul_X_pow.symm
  apply Finset.sum_congr rfl
  intro i _
  rw [derivative_C_mul_X_pow, Nat.cast_add, Nat.cast_one,
    div_mul_cancel₀ _ (by positivity), Nat.add_sub_cancel]

private theorem primitive_eval (d : ℝ) (R : ℝ[X]) : (primitive d R).eval 0 = d := by
  simp [primitive, eval_finsetSum]

theorem deriv_profile (c : ℝ) (P : ℝ[X]) :
    deriv (profile c P) = profile c (shift c P) := by
  funext s
  have h := (((hasDerivAt_id' s).const_mul (-c)).exp.mul (P.hasDerivAt s)).deriv
  unfold profile shift
  refine h.trans ?_
  rw [eval_sub, eval_mul, eval_C]
  ring

private theorem profile_operator (c : ℝ) (P : ℝ[X]) (s : ℝ) :
    deriv (deriv (profile c P)) s + c * deriv (profile c P) s =
    profile c (shift c (derivative P)) s := by
  rw [deriv_profile, deriv_profile]
  simp only [profile, shift, map_sub, derivative_C_mul, eval_sub, eval_mul, eval_C]
  ring

theorem poly_equation (a b : ℝ → ℝ) (d : ℕ → ℝ) (ha : 0 < a 0) (j : ℕ) :
    shift (a 0) (derivative (poly a b d j)) =
      -∑ i ∈ Finset.range j, forcingTerm a b i (poly a b d (j-(i+1))) := by
  rw [poly.eq_1, primitive_deriv, (inverse_correct (a 0) ha).2,
    ← Fin.sum_univ_eq_sum_range (fun i => forcingTerm a b i (poly a b d (j-(i+1))))]

theorem layer_correct : layerSpec := by
  intro a b d ha
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · intro s
    rw [poly.eq_1]
    simp [inverse_zero, primitive, profile, mul_comm]
  · intro j
    rw [poly.eq_1]
    simp [profile, primitive_eval]
  · intro j s
    rw [profile_operator, poly_equation a b d ha]
    simp only [deriv_profile]
    unfold profile
    rw [eval_neg, eval_finsetSum, mul_neg, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    simp only [forcingTerm, eval_add, eval_mul, eval_C, eval_pow, eval_X]
    ring

end JointExpansions.AN15.InnerLayer
