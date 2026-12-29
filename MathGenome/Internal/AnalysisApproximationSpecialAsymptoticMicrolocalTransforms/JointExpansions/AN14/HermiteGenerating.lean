import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.HermiteGenerating
import Mathlib.Analysis.Complex.TaylorSeries

open Polynomial
noncomputable section
namespace JointExpansions.AN14

private theorem derivative_succ (n : ℕ) :
    derivative (hermitePhys (n+1)) = C (2 * ((n+1 : ℕ) : ℝ)) * hermitePhys n := by
  induction n with
  | zero => simp [hermitePhys, derivative_mul]
  | succ n ih =>
    rw [hermitePhys, map_sub, derivative_mul, ih, derivative_mul,
      derivative_mul, hermitePhys]
    simp only [derivative_C, derivative_X, zero_mul, zero_add, mul_one,
      Nat.cast_succ, mul_add, map_add]
    ring

theorem hermitePhys_derivative :
    ∀ n : ℕ, 1 ≤ n → derivative (hermitePhys n) = C (2 * (n : ℝ)) * hermitePhys (n-1) := by
  rintro (_ | n) hn
  · omega
  · exact derivative_succ n

theorem hermitePhys_recurrence :
    ∀ n : ℕ, 1 ≤ n → hermitePhys (n+1) =
      C 2 * X * hermitePhys n - C (2 * (n : ℝ)) * hermitePhys (n-1) := by
  intro n hn
  rw [hermitePhys, hermitePhys_derivative n hn]

private theorem generating_derivs (x : ℝ) (n : ℕ) :
    iteratedDeriv n (fun t : ℂ => Complex.exp (2 * (x : ℂ) * t - t^2)) =
    fun t : ℂ => aeval ((x : ℂ) - t) (hermitePhys n) *
      Complex.exp (2 * (x : ℂ) * t - t^2) := by
  induction n with
  | zero => ext1 t; simp [hermitePhys]
  | succ n ih =>
    rw [iteratedDeriv_succ, ih]
    funext t
    have hp := ((hermitePhys n).hasDerivAt_aeval ((x : ℂ) - t)).comp t
      ((hasDerivAt_id' t).const_sub (x : ℂ))
    have he := (((hasDerivAt_id' t).const_mul (2 * (x : ℂ))).sub
      ((hasDerivAt_id' t).pow 2)).cexp
    refine (hp.mul he).deriv.trans ?_
    simp [hermitePhys]
    ring

theorem hermitePhys_generating :
    ∀ (x : ℝ) (t : ℂ), HasSum
      (fun n : ℕ => Complex.ofReal ((hermitePhys n).eval x) * t^n / n.factorial)
      (Complex.exp (2 * (x : ℂ) * t - t^2)) := by
  intro x t
  have hf : Differentiable ℂ (fun z : ℂ => Complex.exp (2 * (x : ℂ) * z - z^2)) := by
    fun_prop
  convert Complex.hasSum_taylorSeries_of_entire hf 0 t using 1
  funext n
  rw [generating_derivs]
  simp only [sub_zero, mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, Complex.exp_zero, mul_one, smul_eq_mul]
  rw [show aeval (x : ℂ) (hermitePhys n) = Complex.ofReal ((hermitePhys n).eval x) from
    aeval_algebraMap_apply_eq_algebraMap_eval x (hermitePhys n)]
  ring

theorem hermitePhys_branch :
    ∀ x : ℝ, AnalyticAt ℂ (fun t : ℂ => Complex.exp (2 * (x : ℂ) * t - t^2)) 0 ∧
      Complex.exp (2 * (x : ℂ) * 0 - (0 : ℂ)^2) = 1 := by
  intro x
  constructor
  · exact (show Differentiable ℂ (fun t : ℂ => Complex.exp (2 * (x : ℂ) * t - t^2))
      by fun_prop).analyticAt _
  · simp

end JointExpansions.AN14
