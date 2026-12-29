import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.Legendre
import MathGenome.Internal.ODEDynamics.D13Unified.Ch09.Legendre
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.FieldDivision

namespace FourVolumes.EQ02
open Polynomial D13Unified.Ch09.Legendre
open scoped ComplexConjugate

private lemma equation (m : ℕ) (p : ℂ[X]) :
    SolvesLegendre m p ↔
      (X ^ 2 - 1) * p.derivative.derivative + 2 * X * p.derivative =
        C ((m : ℂ) * (m + 1)) * p := by
  have hd : deriv (fun w : ℂ => p.eval w) = fun w => p.derivative.eval w :=
    funext fun _ => p.deriv
  unfold SolvesLegendre
  rw [hd]
  constructor
  · intro h
    apply Polynomial.funext
    intro z
    specialize h z
    simp only [Polynomial.deriv, eval_add, eval_mul, eval_sub, eval_pow, eval_X,
      eval_one, eval_C, eval_ofNat] at h ⊢
    linear_combination -h
  · intro h z
    have he := congrArg (fun r : ℂ[X] => r.eval z) h
    simp only [Polynomial.deriv, eval_add, eval_mul, eval_sub, eval_pow, eval_X,
      eval_one, eval_C, eval_ofNat] at he ⊢
    linear_combination -he

private noncomputable def P (m : ℕ) := (legendre m).map Complex.ofRealHom

private lemma canonical (m : ℕ) :
    P m ≠ 0 ∧ (P m).natDegree = m ∧ SolvesLegendre m (P m) := by
  obtain ⟨hn, hd, hs⟩ := legendre_polynomial m
  unfold P
  refine ⟨?_, by rw [natDegree_map, hd], ?_⟩
  · simpa using hn
  · rw [equation]
    have h := congrArg (Polynomial.map Complex.ofRealHom) ((solution_iff m _).mp hs)
    simpa [eigenvalue] using h

private lemma eulerCoeff (p : ℂ[X]) (n : ℕ) :
    (X * p.derivative).coeff n = (n : ℂ) * p.coeff n := by
  cases n <;> simp [coeff_derivative, mul_comm]

private lemma top (m : ℕ) (p : ℂ[X]) (h : SolvesLegendre m p) (hn : p ≠ 0) :
    p.coeff m ≠ 0 := by
  rw [equation] at h
  have he : X * (X * p.derivative).derivative + X * p.derivative =
      C ((m : ℂ) * (m + 1)) * p + p.derivative.derivative := by
    simp only [derivative_mul, derivative_X, one_mul]
    linear_combination h
  let n := p.natDegree
  have hc := congrArg (fun r : ℂ[X] => r.coeff n) he
  simp only [coeff_add, eulerCoeff, coeff_C_mul, coeff_derivative,
    coeff_eq_zero_of_natDegree_lt (show p.natDegree < n+1+1 by unfold n; omega),
    zero_mul, add_zero] at hc
  have ht : p.coeff n ≠ 0 := by
    rw [show n = p.natDegree from rfl, coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr hn
  have heq : (n : ℂ) * (n + 1) = (m : ℂ) * (m + 1) := by
    apply mul_right_cancel₀ ht
    linear_combination hc
  have hr : eigenvalue n = eigenvalue m := by
    apply Complex.ofReal_injective
    simpa [eigenvalue] using heq
  rwa [← eigenvalue_injective hr]

private lemma spanSolution (m : ℕ) (p : ℂ[X]) (hp : SolvesLegendre m p) :
    ∃ c : ℂ, p = C c * P m := by
  obtain ⟨hn, _, hs⟩ := canonical m
  have ht := top m _ hs hn
  let c := p.coeff m / (P m).coeff m
  refine ⟨c, sub_eq_zero.mp ?_⟩
  have hr : SolvesLegendre m (p - C c * P m) := by
    rw [equation] at hp hs ⊢
    simp only [derivative_sub, derivative_mul, derivative_C, zero_mul, zero_add]
    linear_combination hp - C c * hs
  by_contra h
  apply top m _ hr h
  rw [coeff_sub, coeff_C_mul, div_mul_cancel₀ _ ht, sub_self]

private lemma evalP (m : ℕ) (x : ℝ) :
    (P m).eval (x : ℂ) = (↑((legendre m).eval x) : ℂ) :=
  by simpa [P] using (eval_map_apply (p := legendre m) Complex.ofRealHom x)

private lemma scaledIntegral (m k : ℕ) (h : m ≠ k) (c : ℂ) :
    (∫ x : ℝ in (-1)..1, c * (↑((legendre m).eval x * (legendre k).eval x) : ℂ)) = 0 := by
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
    legendre_orthogonal m k h, Complex.ofReal_zero, mul_zero]

theorem legendrePolynomials : legendreStatement := by
  constructor
  · intro m
    obtain ⟨hn, hd, hs⟩ := canonical m
    exact ⟨P m, hn, hd, hs, spanSolution m⟩
  · intro m k p q h hp hq
    obtain ⟨a, rfl⟩ := spanSolution m p hp
    obtain ⟨b, rfl⟩ := spanSolution k q hq
    constructor
    · refine Eq.trans ?_ (scaledIntegral m k h (a * b))
      apply intervalIntegral.integral_congr
      intro x _
      simp only [eval_mul, eval_C, evalP, Complex.ofReal_mul]
      ring
    · refine Eq.trans ?_ (scaledIntegral m k h (a * conj b))
      apply intervalIntegral.integral_congr
      intro x _
      simp only [eval_mul, eval_C, evalP, Complex.ofReal_mul, map_mul, Complex.conj_ofReal]
      ring

end FourVolumes.EQ02
