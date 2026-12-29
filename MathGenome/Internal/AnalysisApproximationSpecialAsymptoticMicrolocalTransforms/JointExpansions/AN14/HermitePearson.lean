import Mathlib.Tactic.LinearCombination
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.HermitePearson
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.HermiteRodrigues

open Polynomial Real MeasureTheory Filter
open scoped Topology
noncomputable section
namespace JointExpansions.AN14

theorem hermitePhys_equation :
    ∀ n : ℕ, derivative (derivative (hermitePhys n)) -
    C 2 * X * derivative (hermitePhys n) + C (2 * (n : ℝ)) * hermitePhys n = 0 := by
  intro n
  induction n with
  | zero => simp [hermitePhys]
  | succ n ih =>
    have hd : derivative (hermitePhys (n+1)) =
        C (2 * ((n+1 : ℕ) : ℝ)) * hermitePhys n := by
      rw [hermitePhys, map_sub, derivative_mul, derivative_C_mul_X]
      push_cast
      rw [mul_add, mul_one, _root_.map_add]
      linear_combination -ih
    rw [hd, derivative_C_mul, hermitePhys]
    ring

section
variable {K : Type} [Field K] [CharZero K]

private theorem solution_degree (n : ℕ) (p : K[X]) (hp : p ≠ 0)
    (h : derivative (derivative p) - C 2 * X * derivative p +
      C (2 * (n : K)) * p = 0) : p.natDegree = n := by
  have hx (k : ℕ) : (X * derivative p).coeff k = p.coeff k * (k : K) := by
    cases k with
    | zero => simp
    | succ k => rw [coeff_X_mul, coeff_derivative, Nat.cast_succ]
  have hc := congrArg (fun q : K[X] => q.coeff p.natDegree) h
  simp only [coeff_add, coeff_sub, mul_assoc (C (2 : K)) X, coeff_C_mul, hx,
    coeff_derivative, coeff_zero,
    coeff_eq_zero_of_natDegree_lt (show p.natDegree < p.natDegree + 1 + 1 by omega)] at hc
  have he : ((p.natDegree : K) - n) * p.leadingCoeff = 0 := by
    unfold leadingCoeff
    linear_combination -hc / 2
  exact_mod_cast sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_right (leadingCoeff_ne_zero.mpr hp))

private theorem solution_span (n : ℕ) (H : K[X]) (hn : H.coeff n ≠ 0)
    (hH : derivative (derivative H) - C 2 * X * derivative H +
      C (2 * (n : K)) * H = 0) (p : K[X]) :
    derivative (derivative p) - C 2 * X * derivative p +
      C (2 * (n : K)) * p = 0 ↔ ∃ c : K, p = C c * H := by
  constructor
  · intro h
    let c := p.coeff n / H.coeff n
    refine ⟨c, sub_eq_zero.mp ?_⟩
    by_contra hne
    have hd := solution_degree n (p - C c * H) hne (by
      simp only [map_sub, derivative_C_mul]
      linear_combination h - C c * hH)
    apply leadingCoeff_ne_zero.mpr hne
    rw [leadingCoeff, hd, coeff_sub, coeff_C_mul, div_mul_cancel₀ _ hn, sub_self]
  · rintro ⟨c, rfl⟩
    rw [derivative_C_mul, derivative_C_mul]
    linear_combination C c * hH

end

private theorem hermite_coeff_ne (n : ℕ) : (hermitePhys n).coeff n ≠ 0 := by
  have h := (hermitePhys_degree n).2
  rw [leadingCoeff, natDegree_eq_of_degree_eq_some (hermitePhys_degree n).1] at h
  rw [h]
  positivity

theorem hermitePhys_solutions :
    ∀ (n : ℕ) (p : ℝ[X]),
    derivative (derivative p) - C 2 * X * derivative p + C (2 * (n : ℝ)) * p = 0 ↔
      ∃ c : ℝ, p = C c * hermitePhys n :=
  fun n => solution_span n _ (hermite_coeff_ne n) (hermitePhys_equation n)

theorem hermitePhys_solutions_complex :
    ∀ (n : ℕ) (p : ℂ[X]),
    derivative (derivative p) - C 2 * X * derivative p + C (2 * (n : ℂ)) * p = 0 ↔
      ∃ c : ℂ, p = C c * (hermitePhys n).map Complex.ofRealHom := by
  intro n
  apply solution_span
  · simpa using hermite_coeff_ne n
  · have h := congrArg (Polynomial.map Complex.ofRealHom) (hermitePhys_equation n)
    simpa [derivative_map] using h

private theorem gaussian_deriv (p : ℝ[X]) (x : ℝ) :
    HasDerivAt (fun t : ℝ => p.eval t * exp (-(t^2)))
      ((derivative p - C 2 * X * p).eval x * exp (-(x^2))) x := by
  convert (p.hasDerivAt x).mul (((hasDerivAt_id' x).pow 2).neg.exp) using 1
  simp
  ring

theorem hermite_boundary :
    ∀ p : ℝ[X], Tendsto (fun x : ℝ => p.eval x * exp (-(x^2))) atBot (𝓝 0) ∧
    Tendsto (fun x : ℝ => p.eval x * exp (-(x^2))) atTop (𝓝 0) := by
  intro p
  exact ⟨tendsto_zero_of_hasDerivAt_of_integrableOn_Iic (a := 0)
      (fun x _ => gaussian_deriv p x) (gaussian_integrable _).integrableOn
      (gaussian_integrable p).integrableOn,
    tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi (a := 0)
      (fun x _ => gaussian_deriv p x) (gaussian_integrable _).integrableOn
      (gaussian_integrable p).integrableOn⟩

private theorem gaussian_parts (f g : ℝ[X]) :
    (∫ x : ℝ, (derivative (derivative f) - C 2 * X * derivative f).eval x *
      g.eval x * exp (-(x^2))) =
      -(∫ x : ℝ, (derivative f).eval x * (derivative g).eval x * exp (-(x^2))) := by
  let p := derivative f * g
  have h := integral_of_hasDerivAt_of_tendsto (gaussian_deriv p)
    (gaussian_integrable _) (hermite_boundary p).1 (hermite_boundary p).2
  have he : derivative p - C 2 * X * p =
      (derivative (derivative f) - C 2 * X * derivative f) * g +
      derivative f * derivative g := by
    unfold p
    rw [derivative_mul]
    ring
  rw [he, sub_zero] at h
  simp only [eval_add, add_mul] at h
  rw [integral_add (gaussian_integrable _) (gaussian_integrable _)] at h
  simpa only [eval_mul] using eq_neg_of_add_eq_zero_left h
theorem hermite_symmetry :
  ∀ f g : ℝ[X],
    (∫ x : ℝ, (derivative (derivative f) - C 2 * X * derivative f).eval x *
      g.eval x * exp (-(x^2))) =
      -(∫ x : ℝ, (derivative f).eval x * (derivative g).eval x * exp (-(x^2))) ∧
    -(∫ x : ℝ, (derivative f).eval x * (derivative g).eval x * exp (-(x^2))) =
      ∫ x : ℝ, f.eval x * (derivative (derivative g) - C 2 * X * derivative g).eval x *
        exp (-(x^2))
    := by
  intro f g
  refine ⟨gaussian_parts f g, ?_⟩
  simpa only [mul_comm (g.derivative.eval _) (f.derivative.eval _),
    mul_comm _ (f.eval _)] using (gaussian_parts g f).symm

end JointExpansions.AN14
