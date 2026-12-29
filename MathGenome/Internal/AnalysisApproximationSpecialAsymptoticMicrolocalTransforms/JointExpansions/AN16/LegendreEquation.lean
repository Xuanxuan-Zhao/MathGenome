import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.LegendreEnergy
import Mathlib.Algebra.Polynomial.Expand

open Polynomial Set Filter
open scoped Topology
namespace JointExpansions.AN16
open AN13

private lemma evalIterate (n : ℕ) (p : ℝ[X]) :
    iteratedDeriv n (fun x => p.eval x) = fun x => (derivative^[n] p).eval x := by
  induction n with
  | zero => simp
  | succ n ih =>
    funext x
    rw [iteratedDeriv_succ, ih, Function.iterate_succ_apply']
    exact ((derivative^[n] p).hasDerivAt x).deriv

theorem legendreRodrigues (l : ℕ) : legendre l = C ((2 ^ l * (l.factorial : ℝ))⁻¹) *
    (derivative^[l]) ((X ^ 2 - 1) ^ l) := by
  apply eq_of_infinite_eval_eq
  apply (Set.Ioo_infinite (show (-1 : ℝ) < 1 by norm_num)).mono
  intro x hx
  let q : ℝ[X] := (X ^ 2 - 1) ^ l
  have he : jacobiRodriguesInput 0 0 l =ᶠ[𝓝 x] fun t => (-1:ℝ)^l * q.eval t := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with t ht
    simp only [jacobiRodriguesInput, Specs.JointExpansions.AN13.jacobiRodriguesInput,
      Specs.JointExpansions.AN13.jacobiWeight, ite_eq_left (show -1 < t ∧ t < 1 from ht), add_zero, Real.rpow_natCast,
      q, eval_pow, eval_sub, eval_X, eval_one, ← mul_pow]
    congr 1
    ring
  have hw : jacobiWeight 0 0 x = 1 := by
    simp [jacobiWeight, Specs.JointExpansions.AN13.jacobiWeight, hx.1, hx.2]
  change (jacobi 0 0 l).eval x = (C _ * (derivative^[l]) q).eval x
  rw [jacobiRodrigues 0 0 l (by norm_num) (by norm_num) x hx, hw,
    he.iteratedDeriv_eq l, iteratedDeriv_const_mul_field _ (fun t => q.eval t),
    evalIterate, eval_mul, eval_C, mul_one, div_eq_mul_inv]
  have hsign : (-1:ℝ)^l * (-1)^l = 1 := by rw [← mul_pow]; norm_num
  linear_combination (2 ^ l * (l.factorial : ℝ))⁻¹ * ((derivative^[l]) q).eval x * hsign

theorem legendreNormalized (l : ℕ) : (legendre l).eval 1 = 1 := legendreAtOne l

private lemma fluxDeriv {K : Type} [Field K] (u : K[X]) :
    derivative ((1 - X ^ 2) * derivative u) =
      (1 - X ^ 2) * derivative (derivative u) - 2 * X * derivative u := by
  simp [derivative_mul, derivative_pow, map_ofNat]
  ring

theorem legendreEquation (l : ℕ) :
    (1 - X ^ 2) * derivative (derivative (legendre l)) -
    2 * X * derivative (legendre l) + C ((l : ℝ) * (l + 1)) * legendre l = 0 := by
  rw [← fluxDeriv, ← legendreEigen, add_neg_cancel]

private lemma zeroCoeff (l : ℕ) : (legendre l).eval 0 =
    ((2:ℝ)^l)⁻¹ * (expand ℝ 2 ((X + C (-1)) ^ l)).coeff l := by
  rw [legendreRodrigues, ← coeff_zero_eq_eval_zero, coeff_C_mul, coeff_iterate_derivative,
    zero_add, Nat.descFactorial_self, nsmul_eq_mul, map_pow, map_add, expand_X, expand_C,
    map_neg, map_one, ← sub_eq_add_neg]
  have hf : (l.factorial : ℝ) ≠ 0 := by positivity
  field_simp

theorem legendreOddZero (j : ℕ) : (legendre (2*j+1)).eval 0 = 0 := by
  rw [zeroCoeff, coeff_expand (by decide : 0 < 2), ite_eq_right (by omega), mul_zero]

theorem legendreEvenZero (j : ℕ) :
    (legendre (2*j)).eval 0 = (-1 : ℝ)^j * (4^j)⁻¹ * ((2*j).choose j : ℝ) := by
  rw [zeroCoeff, coeff_expand_mul' (by decide : 0 < 2), coeff_X_add_C_pow,
    show 2*j-j = j by omega, pow_mul, show (2:ℝ)^2 = 4 by norm_num]
  ring

variable {K : Type} [Field K] [CharZero K]

private lemma coeffEuler (u : K[X]) (m : ℕ) :
    (X * derivative u).coeff m = (m : K) * u.coeff m := by
  cases m with
  | zero => simp
  | succ m => rw [coeff_X_mul, coeff_derivative]; push_cast; ring

private lemma solutionDegree (l : ℕ) (u : K[X]) (hu : u ≠ 0)
    (he : -derivative ((1 - X^2) * derivative u) = C ((l:K)*(l+1)) * u) :
    u.natDegree = l := by
  let m := u.natDegree
  have h := congrArg (fun p : K[X] => p.coeff m) he
  rw [coeff_neg, coeff_derivative, sub_mul, one_mul, coeff_sub, coeff_derivative,
    coeff_eq_zero_of_natDegree_lt (show u.natDegree < m + 1 + 1 by unfold m; omega),
    sq, mul_assoc, coeff_X_mul, coeffEuler, coeff_C_mul] at h
  push_cast at h
  have hm : u.coeff m ≠ 0 := leadingCoeff_ne_zero.mpr hu
  have hd : ((m:K) - l) * ((m:K) + l + 1) = 0 := by
    apply mul_right_cancel₀ hm
    linear_combination h
  have hp : (m:K) + l + 1 ≠ 0 := by
    exact_mod_cast (show m + l + 1 ≠ 0 by omega)
  have eq := sub_eq_zero.mp ((mul_eq_zero.mp hd).resolve_right hp)
  exact_mod_cast eq

theorem legendreUnique [Algebra ℝ K] (l : ℕ) (u : K[X])
    (hu : (1 - X ^ 2) * derivative (derivative u) - 2 * X * derivative u +
      C ((l : K) * (l + 1)) * u = 0) :
    u = C (u.eval 1) * (legendre l).map (algebraMap ℝ K) := by
  let f := algebraMap ℝ K
  let p := (legendre l).map f
  have hp1 : p.eval 1 = 1 := by
    rw [show p = (legendre l).map f from rfl, eval_map]
    simpa using (eval₂_at_apply (p := legendre l) f 1).trans (by rw [legendreNormalized, map_one])
  have hp : -derivative ((1 - X^2) * derivative p) = C ((l:K)*(l+1)) * p := by
    have h := congrArg (Polynomial.map f) (legendreEigen l)
    simpa [p, derivative_map] using h
  have hp0 : p ≠ 0 := by
    intro h
    simp [h] at hp1
  have hl : p.coeff l ≠ 0 := by
    rw [← solutionDegree l p hp0 hp, coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr hp0
  let a := u.coeff l / p.coeff l
  let v := u - C a * p
  have hv : v.coeff l = 0 := by
    rw [show v = u - C a * p from rfl, coeff_sub, coeff_C_mul, div_mul_cancel₀ _ hl, sub_self]
  have he : -derivative ((1 - X^2) * derivative v) = C ((l:K)*(l+1)) * v := by
    rw [← fluxDeriv] at hu
    unfold v
    rw [map_sub, derivative_C_mul, mul_sub, mul_left_comm (1 - X^2) (C a), map_sub,
      derivative_C_mul]
    linear_combination -hu - C a * hp
  have hz : v = 0 := by
    by_contra hn
    rw [← solutionDegree l v hn he, coeff_natDegree] at hv
    exact leadingCoeff_ne_zero.mpr hn hv
  have ha : u = C a * p := sub_eq_zero.mp hz
  have h1 : u.eval 1 = a := by rw [ha, eval_mul, eval_C, hp1, mul_one]
  rw [h1]
  exact ha

end JointExpansions.AN16
