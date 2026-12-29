import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.JacobiParts
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.LegendreNorm
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Nat.Factorial.BigOperators

noncomputable section
open Polynomial
namespace JointExpansions.AN13

private lemma binomNat (n j : ℕ) (h : j ≤ n) :
    Specs.JointExpansions.AN13.realBinom n j = (n.choose j : ℝ) := by
  unfold Specs.JointExpansions.AN13.realBinom
  rw [div_eq_iff (by positivity : (j.factorial : ℝ) ≠ 0), mul_comm]
  rw [← Nat.cast_mul, ← Nat.descFactorial_eq_factorial_mul_choose,
    Nat.descFactorial_eq_prod_range, Nat.cast_prod]
  exact Finset.prod_congr rfl fun i hi => (Nat.cast_sub ((Finset.mem_range.mp hi).le.trans h)).symm

theorem legendreAtOne (n : ℕ) : (legendre n).eval 1 = 1 := by
  unfold legendre Specs.JointExpansions.AN13.legendre Specs.JointExpansions.AN13.jacobi
  rw [eval_mul, eval_C, eval_finsetSum, Finset.sum_eq_single_of_mem n (by simp)]
  · simp [binomNat n n le_rfl, binomNat n 0 (Nat.zero_le _), one_add_one_eq_two]
  · intro j hj h
    have hn : n - j ≠ 0 := by have := Finset.mem_range.mp hj; omega
    simp [zero_pow hn]

theorem legendreAtNegOne (n : ℕ) : (legendre n).eval (-1) = (-1 : ℝ)^n := by
  unfold legendre Specs.JointExpansions.AN13.legendre Specs.JointExpansions.AN13.jacobi
  rw [eval_mul, eval_C, eval_finsetSum, Finset.sum_eq_single_of_mem 0 (by simp)]
  · simp [binomNat n n le_rfl, binomNat n 0 (Nat.zero_le _),
      show (-1 : ℝ) - 1 = -1 * 2 by norm_num]
    field_simp
    rw [← mul_pow]
    norm_num
  · intro j _ h
    simp [zero_pow h]

private lemma topCoeff (n : ℕ) :
    (legendre n).coeff n = ((2:ℝ)^n)⁻¹ * n.centralBinom := by
  unfold legendre Specs.JointExpansions.AN13.legendre Specs.JointExpansions.AN13.jacobi
  rw [coeff_C_mul, finsetSum_coeff, Nat.centralBinom, ← Nat.sum_range_choose_sq, Nat.cast_sum]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  have h := Finset.mem_range_succ_iff.mp hj
  have hm : Monic ((X - C (1:ℝ))^(n-j) * (X + C (1:ℝ))^j) :=
    ((monic_X_sub_C _).pow _).mul ((monic_X_add_C _).pow _)
  unfold Monic leadingCoeff at hm
  rw [natDegree_mul (by exact (monic_X_sub_C _ |>.pow _).ne_zero)
    (by exact (monic_X_add_C _ |>.pow _).ne_zero), natDegree_pow, natDegree_pow,
    natDegree_X_sub_C, natDegree_X_add_C, mul_one, mul_one, Nat.sub_add_cancel h, C_1] at hm
  rw [mul_assoc, coeff_C_mul, hm, mul_one, add_zero, binomNat n j h,
    binomNat n _ (Nat.sub_le _ _), Nat.choose_symm h, Nat.cast_pow, sq]

private lemma nthDeriv (n : ℕ) :
    derivative^[n] (legendre n) = C ((n.factorial : ℝ) * (legendre n).coeff n) := by
  ext m
  rw [coeff_iterate_derivative, coeff_C]
  by_cases h : m = 0
  · simp [h, Nat.descFactorial_self, nsmul_eq_mul]
  · have hd : (legendre n).natDegree ≤ n := jacobiDegreeLe 0 0 n
    rw [coeff_eq_zero_of_natDegree_lt (by omega), smul_zero]
    simp [h]

private def moment (n : ℕ) : ℝ := ∫ x in (-1 : ℝ)..1, (1 - x^2)^n

private lemma momentStep (n : ℕ) :
    (2 * ((n:ℝ)+1) + 1) * moment (n+1) = 2 * (n+1:ℝ) * moment n := by
  let a : ℝ := 2 * (n+1:ℝ)
  have hi (k : ℕ) : IntervalIntegrable (fun x : ℝ => (1-x^2)^k) MeasureTheory.volume (-1) 1 :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have hd (x : ℝ) : HasDerivAt (fun y : ℝ => y * (1-y^2)^(n+1))
      ((a+1) * (1-x^2)^(n+1) - a * (1-x^2)^n) x := by
    convert (hasDerivAt_id' x).mul (((hasDerivAt_id' x).pow 2).const_sub 1 |>.pow (n+1)) using 1
    dsimp [a]
    push_cast
    ring
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f' := fun x : ℝ => (a+1) * (1-x^2)^(n+1) - a * (1-x^2)^n)
    (fun x _ => hd x) (((hi (n+1)).const_mul (a+1)).sub ((hi n).const_mul a))
  rw [intervalIntegral.integral_sub ((hi (n+1)).const_mul (a+1)) ((hi n).const_mul a),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at he
  apply sub_eq_zero.mp
  exact he.trans (by norm_num)

private lemma momentProduct (n : ℕ) :
    (2 * (n:ℝ) + 1) * n.centralBinom * moment n = 2 * (2^n)^2 := by
  induction n with
  | zero => norm_num [moment]
  | succ n ih =>
    have hb : ((n:ℝ)+1) * (n+1).centralBinom = 2 * (2 * (n:ℝ)+1) * n.centralBinom := by
      exact_mod_cast Nat.succ_mul_centralBinom_succ n
    rw [Nat.cast_succ, pow_succ]
    apply (mul_right_inj' (by positivity : (n:ℝ)+1 ≠ 0)).mp
    calc
      _ = (((n:ℝ)+1) * (n+1).centralBinom) *
          ((2 * ((n:ℝ)+1) + 1) * moment (n+1)) := by ring
      _ = 4 * ((n:ℝ)+1) * ((2 * (n:ℝ)+1) * n.centralBinom * moment n) := by
        rw [hb, momentStep]
        ring
      _ = _ := by rw [ih]; ring

theorem legendreNorm (n : ℕ) :
    (∫ x in (-1 : ℝ)..1, (legendre n).eval x ^ 2) = 2 / (2 * (n : ℝ) + 1) := by
  calc
    _ = ∫ x in (-1 : ℝ)..1, (legendre n).eval x * (jacobi 0 0 n).eval x *
        jacobiWeight 0 0 x := by
      apply intervalIntegral.integral_congr_Ioo_of_le (by norm_num)
      intro x hx
      simp [jacobiWeight, Specs.JointExpansions.AN13.jacobiWeight, hx.1, hx.2, sq]
      exact Or.inl rfl
    _ = (2^n * (n.factorial : ℝ))⁻¹ *
        ∫ x in (-1 : ℝ)..1, ((n.factorial : ℝ) * (legendre n).coeff n) * (1-x^2)^n := by
      rw [jacobiParts 0 0 n (by norm_num) (by norm_num), nthDeriv]
      congr 1
      apply intervalIntegral.integral_congr_Ioo_of_le (by norm_num)
      intro x hx
      simp only [eval_C, jacobiRodriguesInput, Specs.JointExpansions.AN13.jacobiRodriguesInput,
        Specs.JointExpansions.AN13.jacobiWeight, ite_eq_left (show -1 < x ∧ x < 1 from hx),
        add_zero, Real.rpow_natCast, ← mul_pow, show (1-x)*(1+x) = 1-x^2 by ring]
    _ = _ := by
      rw [intervalIntegral.integral_const_mul, topCoeff]
      have h := momentProduct n
      unfold moment at h
      have hf : (n.factorial : ℝ) ≠ 0 := by positivity
      field_simp
      linarith only [h]

end JointExpansions.AN13
