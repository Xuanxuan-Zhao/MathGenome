import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.HermiteRodrigues
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

open MeasureTheory Polynomial Real
noncomputable section
namespace JointExpansions.AN14

private theorem weighted_deriv (n : ℕ) (x : ℝ) :
    HasDerivAt (fun t : ℝ => (hermitePhys n).eval t * exp (-(t^2)))
      (-((hermitePhys (n+1)).eval x * exp (-(x^2)))) x := by
  convert ((hermitePhys n).hasDerivAt x).mul (((hasDerivAt_id' x).pow 2).neg.exp) using 1
  simp [hermitePhys]
  ring

theorem hermitePhys_rodrigues :
  ∀ (n : ℕ) (x : ℝ), (hermitePhys n).eval x =
    (-1)^n * exp (x^2) * iteratedDeriv n (fun t : ℝ => exp (-(t^2))) x := by
  have h (n : ℕ) : iteratedDeriv n (fun t : ℝ => exp (-(t^2))) =
      fun x => (-1)^n * ((hermitePhys n).eval x * exp (-(x^2))) := by
    induction n with
    | zero => ext x; simp [hermitePhys]
    | succ n ih =>
      rw [iteratedDeriv_succ, ih]
      funext x
      rw [((weighted_deriv n x).const_mul ((-1 : ℝ)^n)).deriv, pow_succ]
      ring
  intro n x
  rw [h]; simp only [exp_neg]
  have hs : (-1 : ℝ)^n * (-1)^n = 1 := by rw [← mul_pow]; simp
  calc
    _ = ((-1 : ℝ)^n * (-1)^n) * (exp (x^2) * (exp (x^2))⁻¹) *
          (hermitePhys n).eval x := by rw [hs, mul_inv_cancel₀ (exp_pos _).ne']; ring
    _ = _ := by ring

theorem hermitePhys_degree :
  ∀ n : ℕ, (hermitePhys n).degree = n ∧ (hermitePhys n).leadingCoeff = 2^n := by
  intro n
  induction n with
  | zero => simp [hermitePhys]
  | succ n ih =>
    have hn : hermitePhys n ≠ 0 := leadingCoeff_ne_zero.mp (ih.2 ▸ by positivity)
    have hd : (C 2 * X * hermitePhys n).degree = ↑(n+1) := by
      rw [degree_mul, degree_mul, degree_C (by norm_num : (2 : ℝ) ≠ 0), degree_X, ih.1]
      simp [add_comm]
    have lt := degree_derivative_lt hn
    have hl : (derivative (hermitePhys n)).degree < (C 2 * X * hermitePhys n).degree := by
      rw [hd]
      rw [ih.1] at lt
      exact lt.trans (by exact_mod_cast Nat.lt_succ_self n)
    rw [hermitePhys, degree_sub_eq_left_of_degree_lt hl, leadingCoeff_sub_of_degree_lt hl]
    exact ⟨hd, by rw [leadingCoeff_mul, leadingCoeff_mul, leadingCoeff_C, leadingCoeff_X, ih.2, pow_succ, mul_one, mul_comm]⟩

theorem gaussian_integrable :
  ∀ q : ℝ[X], Integrable (fun x : ℝ => q.eval x * exp (-(x^2))) := by
  intro q
  induction q using Polynomial.induction_on' with
  | add p q hp hq => simp only [eval_add, add_mul]; exact hp.add hq
  | monomial k a =>
    have h := integrable_rpow_mul_exp_neg_mul_sq (b := 1) one_pos
      (s := (k : ℝ)) (by exact lt_of_lt_of_le (by norm_num : (-1 : ℝ) < 0) (by positivity))
    simpa [eval_monomial, mul_assoc] using h.const_mul a

private theorem prod_int (p q : ℝ[X]) :
    Integrable (fun x : ℝ => p.eval x * (q.eval x * exp (-(x^2)))) := by
  simpa only [eval_mul, mul_assoc] using gaussian_integrable (p*q)

theorem hermitePhys_pairing :
  ∀ (n : ℕ) (q : ℝ[X]),
    (∫ x : ℝ, (hermitePhys n).eval x * q.eval x * exp (-(x^2))) =
    ∫ x : ℝ, (derivative^[n] q).eval x * exp (-(x^2)) := by
  intro n
  induction n with
  | zero => intro q; simp [hermitePhys]
  | succ n ih =>
    intro q
    have h := integral_mul_deriv_eq_deriv_mul_of_integrable
      (u := fun x => q.eval x) (u' := fun x => q.derivative.eval x)
      (v := fun x => (hermitePhys n).eval x * exp (-(x^2)))
      (v' := fun x => -((hermitePhys (n+1)).eval x * exp (-(x^2))))
      (fun x _ => q.hasDerivAt x) (fun x _ => weighted_deriv n x)
      (by simp only [Pi.mul_def, mul_neg]; exact (prod_int q (hermitePhys (n+1))).neg)
      (prod_int q.derivative (hermitePhys n)) (prod_int q (hermitePhys n))
    rw [Function.iterate_succ_apply, ← ih]
    simp only [mul_neg, integral_neg, neg_inj, ← mul_assoc] at h
    simpa only [mul_comm (q.eval _) ((hermitePhys _).eval _),
      mul_comm (q.derivative.eval _) ((hermitePhys _).eval _)] using h

private theorem hdeg (n : ℕ) : (hermitePhys n).natDegree = n :=
  natDegree_eq_of_degree_eq_some (hermitePhys_degree n).1

private theorem orth_lt (m n : ℕ) (h : n < m) :
    (∫ x : ℝ, (hermitePhys m).eval x * (hermitePhys n).eval x * exp (-(x^2))) = 0 := by
  rw [hermitePhys_pairing m, iterate_derivative_eq_zero (by rwa [hdeg] : (hermitePhys n).natDegree < m)]
  simp

theorem hermitePhys_orthogonal :
  ∀ m n : ℕ, m ≠ n →
    (∫ x : ℝ, (hermitePhys m).eval x * (hermitePhys n).eval x * exp (-(x^2))) = 0 := by
  intro m n h
  rcases h.lt_or_gt with h | h
  · simpa only [mul_comm ((hermitePhys n).eval _) ((hermitePhys m).eval _)] using orth_lt n m h
  · exact orth_lt m n h

theorem hermitePhys_norm :
  ∀ n : ℕ, (∫ x : ℝ, ((hermitePhys n).eval x)^2 * exp (-(x^2))) =
    2^n * n.factorial * √π := by
  intro n
  have hd : (derivative^[n] (hermitePhys n)).natDegree = 0 :=
    Nat.eq_zero_of_le_zero (by simpa [hdeg] using natDegree_iterate_derivative (hermitePhys n) n)
  have hc : derivative^[n] (hermitePhys n) = C ((2 : ℝ)^n * n.factorial) := by
    rw [eq_C_of_natDegree_eq_zero hd, coeff_iterate_derivative, zero_add,
      Nat.descFactorial_self, nsmul_eq_mul, mul_comm]
    have ht := (hermitePhys_degree n).2
    unfold leadingCoeff at ht
    rw [hdeg] at ht
    rw [ht]
  simp_rw [pow_two ((hermitePhys n).eval _)]
  rw [hermitePhys_pairing n, hc]
  simp only [eval_C, integral_const_mul]
  rw [show (∫ x : ℝ, exp (-(x^2))) = √π by simpa using integral_gaussian 1]

private theorem complex_int (q : ℂ[X]) :
    Integrable (fun x : ℝ => q.eval (x : ℂ) * (exp (-(x^2)) : ℂ)) := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => simp only [eval_add, add_mul]; exact hp.add hq
  | monomial k a =>
    simpa [eval_monomial, mul_assoc] using
      ((gaussian_integrable (X^k)).ofReal (𝕜 := ℂ)).const_mul a

private theorem complex_prod_int (n : ℕ) (q : ℂ[X]) :
    Integrable (fun x : ℝ => Complex.ofReal ((hermitePhys n).eval x) * q.eval (x : ℂ) *
      (exp (-(x^2)) : ℂ)) := by
  have he (x : ℝ) : ((hermitePhys n).map Complex.ofRealHom).eval (x : ℂ) =
      Complex.ofReal ((hermitePhys n).eval x) := by
    rw [eval_map]; exact eval₂_at_apply Complex.ofRealHom x
  simpa only [eval_mul, he] using
    complex_int ((hermitePhys n).map Complex.ofRealHom * q)

theorem hermitePhys_pairing_complex :
  ∀ (n : ℕ) (q : ℂ[X]),
    (∫ x : ℝ, Complex.ofReal ((hermitePhys n).eval x) * q.eval (x : ℂ) * (exp (-(x^2)) : ℂ)) =
    ∫ x : ℝ, (derivative^[n] q).eval (x : ℂ) * (exp (-(x^2)) : ℂ) := by
  intro n q
  induction q using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [iterate_map_add, eval_add, mul_add, add_mul]
    rw [integral_add (complex_prod_int n p) (complex_prod_int n q),
      integral_add (complex_int _) (complex_int _), hp, hq]
  | monomial k a =>
    rw [← C_mul_X_pow_eq_monomial, iterate_derivative_C_mul]
    have h := congrArg Complex.ofReal (hermitePhys_pairing n (X^k))
    simp only [← integral_complex_ofReal, iterate_derivative_X_pow_eq_natCast_mul,
      eval_mul, eval_pow, eval_X, eval_natCast, Complex.ofReal_mul, Complex.ofReal_pow,
      Complex.ofReal_natCast] at h
    simp only [iterate_derivative_X_pow_eq_natCast_mul, eval_mul, eval_C, eval_pow, eval_X,
      eval_natCast, mul_assoc, mul_left_comm (Complex.ofReal ((hermitePhys n).eval _)) a]
    simp only [mul_assoc] at h
    rw [integral_const_mul, integral_const_mul, h]

end JointExpansions.AN14
