import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.C05_FERRERS_GAUSS
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.FerrersEquation
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.C03_ASSOCIATED_LEGENDRE
import Batteries.Tactic.OpenPrivate
import Mathlib.Algebra.Polynomial.Taylor

noncomputable section
open Polynomial Complex Specs.JointExpansions.AN13
namespace JointExpansions.AN14
open private V E ordinary diffEq from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.C03_ASSOCIATED_LEGENDRE

private def D (n m : ℕ) := taylor (1:ℝ) (derivative^[m] (legendre n))

private lemma evalD (n m : ℕ) (u : ℝ) :
    (D n m).eval u = V n m (u+1) := taylor_eval ..

private lemma dD (n m : ℕ) : derivative (D n m) = D n (m+1) := by
  simp [D, taylor_apply, derivative_comp, Function.iterate_succ_apply']

private def Bc (n : ℕ) (μ : ℂ) (k : ℕ) :=
  regGaussCoeff (-n) (n+1) (1-μ) k * (-1/2 : ℂ)^k

private def Represents (n : ℕ) (μ : ℂ) (p : ℝ[X]) :=
  ∀ k, (p.coeff k : ℂ) = Bc n μ k

private lemma initial (n : ℕ) : Represents n 0 (D n 0) := by
  intro k
  have h : V n k 1 = (k.factorial : ℝ) * (D n 0).coeff k := by
    unfold V D
    rw [taylor_coeff, ← factorial_smul_hasseDeriv]
    simp [nsmul_eq_mul]
  apply mul_left_cancel₀ (show (k.factorial : ℂ) ≠ 0 by exact_mod_cast Nat.factorial_ne_zero k)
  rw [← ofReal_natCast, ← ofReal_mul, ← h, ofReal_natCast]
  clear h
  induction k with
  | zero =>
    have e : V n 0 1 = 1 := AN13.legendreAtOne n
    simp [e, Bc, regGaussCoeff, rising]
  | succ k ih =>
    have e := diffEq n k 1
    simp only [one_pow, sub_self, zero_mul, mul_one, zero_sub, E] at e
    have ec := congrArg Complex.ofReal e
    push_cast at ec
    rw [ih] at ec
    have r := regGauss_recurrence (-n) (n+1) (1-0) k
    unfold Bc at ec ⊢
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, pow_succ]
    apply mul_left_cancel₀ (show 2*((k:ℂ)+1) ≠ 0 by
      have h : (k:ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
      exact mul_ne_zero two_ne_zero h)
    linear_combination -ec + (k.factorial : ℂ) * (-1/2 : ℂ)^k * r

private lemma shiftB (n : ℕ) (μ : ℂ) (k : ℕ) :
    Bc n (μ+1) k = (k-μ) * Bc n μ k := by
  have h : ((k:ℂ)-μ) * (Gamma (k-μ+1))⁻¹ = (Gamma (k-μ))⁻¹ := by
    by_cases e : (k:ℂ)-μ = 0
    · simp [e]
    rw [Gamma_add_one _ e, mul_inv_rev, mul_comm, mul_assoc, inv_mul_cancel₀ e, mul_one]
  unfold Bc regGaussCoeff
  rw [show 1-(μ+1)+k = k-μ by ring, show 1-μ+k = k-μ+1 by ring]
  simp only [div_eq_mul_inv, mul_inv_rev]
  rw [← h]
  ring

private lemma stepCoeff (p : ℝ[X]) (a : ℝ) (k : ℕ) :
    ((X * derivative p - C a * p).coeff k : ℂ) =
      (k - (a:ℂ)) * (p.coeff k : ℂ) := by
  cases k <;> simp [coeff_X_mul, coeff_derivative] <;> ring

private lemma positiveRep (n m : ℕ) : Represents n m (X^m * D n m) := by
  induction m with
  | zero => simpa using initial n
  | succ m ih =>
    have e : X^(m+1) * D n (m+1) =
        X * derivative (X^m * D n m) - C (m:ℝ) * (X^m * D n m) := by
      rw [derivative_mul, dD, derivative_X_pow, map_natCast]
      cases m with
      | zero => simp
      | succ j =>
        simp only [Nat.succ_sub_one, Nat.cast_succ, pow_succ]
        ring
    intro k
    rw [e, stepCoeff, ih, ofReal_natCast, Nat.cast_succ, shiftB]

private def ratioF (n m : ℕ) : ℝ := (n-m).factorial / ((n+m).factorial : ℝ)

private lemma ratioStep (n m : ℕ) (hm : m+1 ≤ n) :
    ratioF n (m+1) * E n m = ratioF n m := by
  unfold ratioF E
  rw [← Nat.add_assoc, Nat.factorial_succ,
    show (n-m).factorial = (n-m) * (n-(m+1)).factorial by
      convert Nat.factorial_succ (n-(m+1)) using 2 <;> omega]
  push_cast [show m ≤ n by omega]
  have h : ((n+m).factorial : ℝ) ≠ 0 := by positivity
  field_simp
  ring

private def negPoly (n m : ℕ) : ℝ[X] := C (ratioF n m) * (X+2)^m * D n m

private lemma lowerOrder (n m : ℕ) (hm : m+1 ≤ n) :
    X * derivative (negPoly n (m+1)) - C (-(↑(m+1:ℕ) : ℝ)) * negPoly n (m+1) =
      negPoly n m := by
  apply Polynomial.funext
  intro u
  unfold negPoly
  simp only [derivative_mul, derivative_C, derivative_pow, derivative_add, derivative_X,
    derivative_ofNat, dD, Nat.succ_sub_one, eval_sub, eval_mul, eval_X, eval_add,
    eval_C, eval_pow, eval_ofNat, eval_natCast, eval_one, eval_zero, evalD, Nat.cast_succ]
  rw [← ratioStep n m hm, pow_succ]
  linear_combination -ratioF n (m+1) * (u+2)^m * diffEq n m (u+1)

private lemma negativeRep (n m : ℕ) (hm : m ≤ n) :
    Represents n (-m) (negPoly n m) := by
  induction m with
  | zero => simpa [negPoly, ratioF, Nat.factorial_ne_zero] using initial n
  | succ m ih =>
    intro k
    have h := ih (by omega) k
    rw [← lowerOrder n m hm, stepCoeff, ofReal_neg, ofReal_natCast,
      show -(m:ℂ) = -(↑(m+1:ℕ):ℂ)+1 by push_cast; ring, shiftB] at h
    apply mul_left_cancel₀ (show (k:ℂ) - -(↑(m+1:ℕ):ℂ) ≠ 0 by
      rw [sub_neg_eq_add, ← Nat.cast_add]
      exact_mod_cast (show k+(m+1) ≠ 0 by omega))
    exact h

private lemma valueRep {n : ℕ} {μ : ℂ} {p : ℝ[X]} (hp : Represents n μ p)
    (x : ℝ) (hx : x ∈ Set.Ioo (-1 : ℝ) 1) :
    ferrersP n μ x = ferrersFactor μ x * ((p.eval (x-1) : ℝ) : ℂ) := by
  have ht : ‖(((1-x)/2 : ℝ) : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_lt]
    constructor <;> linarith [hx.1, hx.2]
  unfold ferrersP
  congr 1
  apply (regGauss_disk _ _ _ _ ht).1.unique
  rw [eval_eq_sum_range, ofReal_sum]
  have eq : (fun k : ℕ => regGaussCoeff (-(n:ℂ)) (n+1) (1-μ) k *
      (((1-x)/2 : ℝ) : ℂ)^k) = fun k => ((p.coeff k * (x-1)^k : ℝ) : ℂ) := by
    funext k
    rw [ofReal_mul, ofReal_pow, hp, Bc, mul_assoc, ← mul_pow]
    push_cast
    ring
  rw [eq]
  apply hasSum_sum_of_ne_finset_zero
  intro k hk
  simp only [Finset.mem_range] at hk
  simp [coeff_eq_zero_of_natDegree_lt (show p.natDegree < k by omega)]

private lemma factorPower (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (m : ℕ) :
    Complex.exp ((Real.log (a/b) : ℂ) * (m/2 : ℂ)) * (b:ℂ)^m =
      (( (a*b)^((m:ℝ)/2) : ℝ) : ℂ) := by
  have e : a*b = a/b * b^2 := by field_simp
  rw [e, Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_natCast_mul hb.le 2, Real.rpow_def_of_pos (div_pos ha hb)]
  rw [show (↑(2:ℕ):ℝ) * (m/2 : ℝ) = m by push_cast; ring, Real.rpow_natCast]
  push_cast
  rfl

private lemma positiveVal (n m : ℕ) (x : ℝ) (hx : x ∈ Set.Ioo (-1 : ℝ) 1) :
    ferrersP n m x = (_root_.Specs.JointExpansions.AN14.associatedLegendre n m x : ℂ) := by
  rw [valueRep (positiveRep n m) x hx, eval_mul, eval_pow, eval_X, evalD,
    sub_add_cancel, _root_.Specs.JointExpansions.AN14.associatedLegendre, ordinary,
    show x-1 = (-1)*(1-x) by ring, mul_pow, ferrersFactor,
    show 1-x^2 = (1+x)*(1-x) by ring]
  simp only [ofReal_mul]
  rw [← factorPower (1+x) (1-x) (by linarith [hx.1]) (by linarith [hx.2])]
  push_cast
  ring

private lemma negativeVal (n m : ℕ) (hm : m ≤ n) (x : ℝ)
    (hx : x ∈ Set.Ioo (-1 : ℝ) 1) :
    ferrersP n (-(m:ℂ)) x = (-1:ℂ)^m * (n-m).factorial / (n+m).factorial *
      ferrersP n m x := by
  have hl : Real.log ((1+x)/(1-x)) = -Real.log ((1-x)/(1+x)) := by
    rw [← Real.log_inv, inv_div]
  rw [valueRep (negativeRep n m hm) x hx, negPoly, eval_mul, eval_mul, eval_C,
    eval_pow, eval_add, eval_X, eval_ofNat, evalD, sub_add_cancel,
    show x-1+2 = 1+x by ring, ferrersFactor, hl, ofReal_neg, neg_div, neg_mul_neg,
    positiveVal n m x hx, _root_.Specs.JointExpansions.AN14.associatedLegendre,
    ordinary, show 1-x^2 = (1-x)*(1+x) by ring, ratioF]
  simp only [ofReal_mul]
  rw [← factorPower (1-x) (1+x) (by linarith [hx.2]) (by linarith [hx.1])]
  push_cast
  have hs : (-1:ℂ)^m * (-1)^m = 1 := by rw [← mul_pow]; norm_num
  linear_combination (↑(n-m).factorial * (↑(n+m).factorial : ℂ)⁻¹ *
    Complex.exp (↑(Real.log ((1-x)/(1+x))) * (m/2 : ℂ)) *
    (1+(x:ℂ))^m * ↑(V n m x)) * -hs

theorem ferrersGauss : Specs.ferrersGauss :=
  ⟨ferrersP_series, ferrersP_holomorphic, ferrersP_equation,
    fun n m hm x hx => ⟨positiveVal n m x hx, negativeVal n m hm x hx⟩⟩

end JointExpansions.AN14
