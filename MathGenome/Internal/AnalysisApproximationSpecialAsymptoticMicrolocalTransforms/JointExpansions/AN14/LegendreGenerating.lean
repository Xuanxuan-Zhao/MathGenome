import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.JacobiPearson
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.LegendreNorm
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.LegendreGenerating
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.LinearCombination

noncomputable section
open Polynomial JointExpansions.AN13 Specs.JointExpansions.AN14
namespace JointExpansions.AN14

private lemma ladder (n m : ℕ) (a : ℝ)
    (hn : (n : ℝ)*(n+1) = a*(a+1)) (hm : (m : ℝ)*(m+1) = a*(a-1)) :
    C a * X * legendre n + (1-X^2) * derivative (legendre n) = C a * legendre m := by
  let p := legendre n
  let q := C a * X * p + (1-X^2) * derivative p
  have e := jacobiPearson 0 0 n (by norm_num) (by norm_num)
  change jacobiOp 0 0 p + C (jacobiEigenvalue 0 0 n) * p = 0 at e
  simp only [jacobiOp, jacobiEigenvalue, add_zero, sub_zero, hn, map_mul, map_add,
    map_zero, map_one, map_ofNat] at e
  have c2 : C (2 : ℝ) = (2 : ℝ[X]) := by rw [show (2 : ℝ) = 1+1 by norm_num, map_add, map_one]; norm_num
  norm_num at e
  have d : derivative q = C a * X * derivative p - C a ^ 2 * p := by
    unfold q
    simp only [map_add, map_sub, derivative_mul, derivative_C, derivative_X,
      derivative_one, derivative_pow]
    norm_num at e ⊢
    try rw [c2]
    linear_combination e
  have eq : jacobiOp 0 0 q + C (jacobiEigenvalue 0 0 m) * q = 0 := by
    simp only [jacobiOp, jacobiEigenvalue, add_zero, sub_zero, hm, map_mul, map_sub,
      map_zero, map_one, map_ofNat, d, derivative_mul, derivative_C, derivative_X,
      show derivative (C a ^ 2) = 0 by rw [← map_pow, derivative_C]]
    unfold q
    try norm_num
    try rw [c2]
    linear_combination C a * X * e
  obtain ⟨c,hc⟩ := (jacobiSolutions 0 0 m (by norm_num) (by norm_num) q).mp eq
  change q = C c * legendre m at hc
  have h := congrArg (eval 1) hc
  simp [q, p, legendreAtOne] at h
  subst c
  exact hc

theorem legendreRecurrence : legendreRecurrenceType := by
  intro n hn x
  have u := ladder n (n+1) (-(n+1 : ℝ)) (by ring) (by push_cast; ring)
  have l := ladder n (n-1) n rfl (by rw [Nat.cast_sub hn]; push_cast; ring)
  have h := congrArg (eval x) u
  have k := congrArg (eval x) l
  simp only [eval_add, eval_mul, eval_C, eval_X] at h k
  linear_combination h - k

private def Q (x : ℝ) (t : ℂ) := 1 - 2 * (x : ℂ) * t + t^2
private def G (x : ℝ) (t : ℂ) := Q x t ^ (-(1 : ℂ)/2)

private lemma slit {x : ℝ} (hx : |x| ≤ 1) {t : ℂ} (ht : t ∈ Metric.ball (0 : ℂ) 1) :
    Q x t ∈ Complex.slitPlane := by
  have h : ‖t‖ < 1 := by simpa using ht
  have hb : t.re^2 + t.im^2 < 1 := by
    nlinarith [norm_nonneg t, Complex.sq_norm_sub_sq_re t]
  rw [Complex.mem_slitPlane_iff]
  simp [Q, pow_two, Complex.mul_re, Complex.mul_im]
  apply or_iff_not_imp_right.mpr
  intro e
  push Not at e
  have : t.im * (t.re - x) = 0 := by linarith
  rcases mul_eq_zero.mp this with h0|h0
  · rw [h0] at hb ⊢
    have hx2 := sq_le_sq.mpr (show |x| ≤ |(1 : ℝ)| by simpa)
    by_cases hh : t.re - x = 0
    · rw [← sub_eq_zero.mp hh]; nlinarith
    · nlinarith [sq_pos_of_ne_zero hh]
  · rw [sub_eq_zero.mp h0] at hb ⊢
    nlinarith

private lemma dQ (x : ℝ) (t : ℂ) : HasDerivAt (Q x) (2*t - 2*x) t := by
  unfold Q
  convert ((hasDerivAt_const t (1 : ℂ)).sub ((hasDerivAt_id' t).const_mul (2*(x : ℂ)))).add
    ((hasDerivAt_id' t).pow 2) using 1
  <;> norm_num <;> ring

private lemma dG {x : ℝ} (hx : |x| ≤ 1) {t : ℂ} (ht : t ∈ Metric.ball (0 : ℂ) 1) :
    HasDerivAt (G x) (((x : ℂ)-t)*G x t / Q x t) t := by
  have h := slit hx ht
  have hn := Complex.slitPlane_ne_zero h
  unfold G
  convert (dQ x t).cpow_const (c := -(1 : ℂ)/2) h using 1
  rw [Complex.cpow_sub _ _ hn, Complex.cpow_one]
  field_simp
  ring

private lemma analyticG {x : ℝ} (hx : |x| ≤ 1) :
    AnalyticOnNhd ℂ (G x) (Metric.ball 0 1) := by
  apply DifferentiableOn.analyticOnNhd _ Metric.isOpen_ball
  exact fun _ ht => (dG hx ht).differentiableAt.differentiableWithinAt

private lemma ode {x : ℝ} (hx : |x| ≤ 1) (k : ℕ) :
    ∀ t ∈ Metric.ball (0 : ℂ) 1,
    Q x t * iteratedDeriv (k+1) (G x) t =
      (2*k+1 : ℂ) * (x-t) * iteratedDeriv k (G x) t -
        (k : ℂ)^2 * iteratedDeriv (k-1) (G x) t := by
  induction k with
  | zero =>
    intro t ht
    simp only [iteratedDeriv_succ, iteratedDeriv_zero, (dG hx ht).deriv]
    have hn := Complex.slitPlane_ne_zero (slit hx ht)
    norm_num
    field_simp
  | succ k ih =>
    intro t ht
    have an (j : ℕ) : AnalyticOnNhd ℂ (iteratedDeriv j (G x)) (Metric.ball 0 1) := by
      induction j with
      | zero => simpa using analyticG hx
      | succ j hj => rw [iteratedDeriv_succ]; exact hj.deriv
    have D (j : ℕ) : HasDerivAt (iteratedDeriv j (G x)) (iteratedDeriv (j+1) (G x) t) t := by
      rw [iteratedDeriv_succ]
      exact ((an j t ht).differentiableAt).hasDerivAt
    have B : HasDerivAt (fun z => (k : ℂ)^2 * iteratedDeriv (k-1) (G x) z)
        ((k : ℂ)^2 * iteratedDeriv k (G x) t) t := by
      cases k with
      | zero => simp; exact hasDerivAt_const t 0
      | succ j => exact (D j).const_mul _
    have A := ((((hasDerivAt_id' t).const_sub (x : ℂ)).const_mul (2*k+1 : ℂ)).mul (D k)).sub B
    have eq := ((dQ x t).mul (D (k+1))).unique
      (A.congr_of_eventuallyEq (Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds ht) ih))
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    linear_combination eq

private lemma coeffG {x : ℝ} (hx : |x| ≤ 1) (n : ℕ) :
    iteratedDeriv n (G x) 0 = (n.factorial : ℂ) * Complex.ofReal ((legendre n).eval x) := by
  have p0 : legendre 0 = 1 := by
    simp [legendre, Specs.JointExpansions.AN13.legendre, Specs.JointExpansions.AN13.jacobi,
      Specs.JointExpansions.AN13.realBinom]
  have hz : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by simp
  induction n using Nat.twoStepInduction with
  | zero => simp [G, Q, p0]
  | one =>
    have h := ladder 0 1 (-1) (by norm_num) (by norm_num)
    simp [p0] at h
    simpa [G, Q, ← h] using ode hx 0 0 hz
  | more n h0 h1 =>
    have e := ode hx (n+1) 0 hz
    have r := congrArg Complex.ofReal (legendreRecurrence (n+1) (by omega) x)
    simp only [Nat.add_sub_cancel, h0, h1, show Q x 0 = 1 by simp [Q], one_mul, sub_zero] at e
    rw [e, Nat.factorial_succ (n+1), Nat.factorial_succ n]
    simp only [Nat.add_sub_cancel] at r
    push_cast at r ⊢
    linear_combination -((n+1 : ℂ) * n.factorial) * r

theorem legendreGenerating : legendreGeneratingType := by
  intro x hx
  refine ⟨analyticG hx, by simp, ?_⟩
  intro t ht
  have h := Complex.hasSum_taylorSeries_on_ball (analyticG hx).differentiableOn
    (show t ∈ Metric.ball (0 : ℂ) 1 by simpa)
  apply h.congr_fun
  intro n
  rw [coeffG hx, sub_zero, smul_eq_mul, smul_eq_mul]
  have hn : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  field_simp

end JointExpansions.AN14
