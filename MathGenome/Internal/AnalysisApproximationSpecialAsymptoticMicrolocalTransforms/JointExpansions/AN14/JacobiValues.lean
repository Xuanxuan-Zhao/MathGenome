import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.JacobiValues
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.JacobiParts
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.C01_BETA
import Mathlib.RingTheory.Binomial

open Polynomial JointExpansions.AN13
namespace JointExpansions.AN14

private lemma binom_zero (a : ℝ) : realBinom a 0 = 1 := by
  simp [realBinom, Specs.JointExpansions.AN13.realBinom]

theorem jacobiEndpoints (a b : ℝ) (n : ℕ) (_ha : -1 < a) (_hb : -1 < b) :
    (jacobi a b n).eval 1 = realBinom (n + a) n ∧
    (jacobi a b n).eval (-1) = (-1 : ℝ)^n * realBinom (n + b) n := by
  unfold jacobi Specs.JointExpansions.AN13.jacobi
  simp only [eval_mul, eval_C, eval_finsetSum, eval_pow, eval_sub, eval_add, eval_X, eval_one]
  constructor
  · rw [Finset.sum_eq_single_of_mem n (Finset.mem_range.mpr (by omega))]
    · simp only [Nat.sub_self, binom_zero, pow_zero, mul_one, one_add_one_eq_two]
      field_simp
    · intro j hj h
      have := Finset.mem_range.mp hj
      simp [zero_pow (show n - j ≠ 0 by omega)]
  · rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (by omega))]
    · rw [show (-1 : ℝ) - 1 = -1 * 2 by norm_num, mul_pow]
      simp only [Nat.sub_zero, binom_zero, pow_zero, mul_one, one_mul]
      field_simp
    · intro j _ h
      simp [zero_pow h]

private lemma binom_choose (a : ℝ) (n : ℕ) : realBinom a n = Ring.choose a n := by
  unfold realBinom Specs.JointExpansions.AN13.realBinom
  rw [div_eq_iff (by positivity), mul_comm, ← nsmul_eq_mul,
    ← Ring.descPochhammer_eq_factorial_smul_choose]
  induction n with
  | zero => simp [smeval_one]
  | succ n ih =>
    rw [Finset.prod_range_succ, descPochhammer_succ_right, smeval_mul, smeval_sub,
      smeval_X, smeval_natCast, ih]
    simp

private lemma topTerm (n j : ℕ) (hj : j ≤ n) :
    (((X - 1 : ℝ[X])^(n-j) * (X + 1)^j)).coeff n = 1 := by
  have hm : (X - 1 : ℝ[X]).natDegree = 1 := by simpa using natDegree_X_sub_C (1 : ℝ)
  have hp : (X + 1 : ℝ[X]).natDegree = 1 := by simp
  have lm : (X - 1 : ℝ[X]).leadingCoeff = 1 := by simpa using leadingCoeff_X_sub_C (1 : ℝ)
  have lp : (X + 1 : ℝ[X]).leadingCoeff = 1 := by simpa using leadingCoeff_X_add_C (1 : ℝ)
  have hd : ((X - 1 : ℝ[X])^(n-j) * (X + 1)^j).natDegree = n := by
    rw [natDegree_mul (pow_ne_zero _ (ne_zero_of_natDegree_gt (n := 0) (by omega)))
      (pow_ne_zero _ (ne_zero_of_natDegree_gt (n := 0) (by omega))), natDegree_pow, natDegree_pow,
      hm, hp, mul_one, mul_one, Nat.sub_add_cancel hj]
  have hl : ((X - 1 : ℝ[X])^(n-j) * (X + 1)^j).leadingCoeff = 1 := by
    rw [leadingCoeff_mul, leadingCoeff_pow, leadingCoeff_pow, lm, lp, one_pow, one_pow, one_mul]
  rwa [leadingCoeff, hd] at hl

private lemma jacobiCoeff (a b : ℝ) (n : ℕ) :
    (jacobi a b n).coeff n = ((2 : ℝ)^n)⁻¹ * realBinom (2*n + a + b) n := by
  unfold jacobi Specs.JointExpansions.AN13.jacobi
  rw [coeff_C_mul, finsetSum_coeff, show (2*n + a + b : ℝ) = (n+a)+(n+b) by ring,
    binom_choose, Ring.add_choose_eq n (Commute.all _ _),
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => Ring.choose (n+a) i * Ring.choose (n+b) j)]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  rw [mul_assoc, coeff_C_mul, topTerm n j (Nat.le_of_lt_succ (Finset.mem_range.mp hj)),
    mul_one, ← binom_choose, ← binom_choose]

theorem jacobiLeading (a b : ℝ) (n : ℕ) (ha : -1 < a) (hb : -1 < b) :
    (jacobi a b n).natDegree = n ∧
    (jacobi a b n).leadingCoeff = ((2 : ℝ)^n)⁻¹ * realBinom (2*n + a + b) n := by
  have h : 0 < realBinom (2*n + a + b) n := by
    unfold realBinom Specs.JointExpansions.AN13.realBinom
    refine div_pos (Finset.prod_pos fun i hi => ?_) (by positivity)
    have hi' : (i : ℝ) + 1 ≤ n := by exact_mod_cast Finset.mem_range.mp hi
    linarith [Nat.cast_nonneg (α := ℝ) i]
  have hd := (jacobiDegreeLe a b n).antisymm (le_natDegree_of_ne_zero
    (show (jacobi a b n).coeff n ≠ 0 by rw [jacobiCoeff]; positivity))
  exact ⟨hd, by rw [leadingCoeff, hd, jacobiCoeff]⟩

private lemma weightIntegral (u v : ℝ) :
    ((∫ x in (-1 : ℝ)..1, jacobiWeight u v x : ℝ) : ℂ) =
      (↑(2 * ((2 : ℝ)^u * 2^v)) : ℂ) *
        Complex.betaIntegral (↑(u+1)) (↑(v+1)) := by
  have hs := intervalIntegral.smul_integral_comp_sub_mul (a := 0) (b := 1)
    (jacobiWeight u v) 2 1
  rw [smul_eq_mul, show (1 - 2 * 1 : ℝ) = -1 by norm_num, mul_zero, sub_zero] at hs
  rw [← hs, Complex.ofReal_mul, ← intervalIntegral.integral_ofReal,
    Complex.ofReal_mul, mul_assoc, Complex.betaIntegral]
  congr 1
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr_Ioo_of_le (by norm_num)
  intro x hx
  obtain ⟨hx, hy⟩ := hx
  dsimp only
  unfold jacobiWeight Specs.JointExpansions.AN13.jacobiWeight
  rw [ite_eq_left (show -1 < 1 - 2*x ∧ 1 - 2*x < 1 by constructor <;> linarith),
    show (1 - (1 - 2*x)) = 2*x by ring,
    show (1 + (1 - 2*x)) = 2*(1-x) by ring,
    Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hx.le, Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (sub_nonneg.mpr hy.le)]
  simp only [Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_one, add_sub_cancel_right,
    Complex.ofReal_cpow hx.le, Complex.ofReal_cpow (sub_nonneg.mpr hy.le), Complex.ofReal_sub]
  ring

theorem jacobiNorm (a b : ℝ) (n : ℕ) (ha : -1 < a) (hb : -1 < b) :
    ((∫ x in (-1 : ℝ)..1, ((jacobi a b n).eval x)^2 * jacobiWeight a b x : ℝ) : ℂ) =
      (((2 : ℝ)^(a+b+1) * realBinom (2*n + a + b) n : ℝ) : ℂ) *
        Complex.betaIntegral (↑(n + a + 1 : ℝ)) (↑(n + b + 1 : ℝ)) := by
  have hd := eq_C_of_natDegree_le_zero ((natDegree_iterate_derivative (jacobi a b n) n).trans
    (Nat.sub_eq_zero_of_le (jacobiDegreeLe a b n)).le)
  rw [coeff_iterate_derivative, zero_add, Nat.descFactorial_self, nsmul_eq_mul, jacobiCoeff] at hd
  simp only [sq]
  rw [jacobiParts a b n ha hb, hd]
  simp only [eval_C, intervalIntegral.integral_const_mul, jacobiRodriguesInput,
    Specs.JointExpansions.AN13.jacobiRodriguesInput]
  rw [← mul_assoc, Complex.ofReal_mul, weightIntegral, ← mul_assoc, ← Complex.ofReal_mul]
  congr 2
  rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2) (a+b) 1, Real.rpow_one,
    Real.rpow_add (by norm_num : (0 : ℝ) < 2) a b,
    Real.rpow_add (by norm_num : (0 : ℝ) < 2) (n : ℝ) a,
    Real.rpow_add (by norm_num : (0 : ℝ) < 2) (n : ℝ) b,
    Real.rpow_natCast]
  field_simp

end JointExpansions.AN14
