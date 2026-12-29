import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.BernsteinShape
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Tactic.Linarith

noncomputable section
namespace JointExpansions.AN13
open Finset Set Polynomial
open scoped Polynomial

private def polySum (n : ℕ) (a : ℕ → ℝ) : ℝ[X] :=
  ∑ j ∈ range (n+1), bernsteinPolynomial ℝ n j * C (a j)

private lemma evalSum (n : ℕ) (a : ℕ → ℝ) :
    (fun x => (polySum n a).eval x) = blend n a := by
  ext x
  simp [polySum, blend, eval_finsetSum]

private lemma derivSum (n : ℕ) (a : ℕ → ℝ) :
    derivative (polySum (n+1) a) = ↑(n+1 : ℕ) * polySum n (diff a) := by
  unfold polySum
  rw [map_sum, sum_range_succ']
  simp only [derivative_mul, derivative_C, mul_zero, add_zero,
    bernsteinPolynomial.derivative_succ, bernsteinPolynomial.derivative_zero,
    Nat.add_sub_cancel, mul_sub, sub_mul, sum_sub_distrib, neg_mul]
  let g := fun j => (↑(n+1 : ℕ) : ℝ[X]) * bernsteinPolynomial ℝ n j * C (a j)
  have hg : (∑ j ∈ range (n+1), g (j+1)) + g 0 = ∑ j ∈ range (n+1), g j := by
    rw [← sum_range_succ', sum_range_succ]
    simp [g, bernsteinPolynomial.eq_zero_of_lt ℝ (Nat.lt_succ_self n)]
  unfold g at hg
  rw [← sub_eq_add_neg, ← sub_add_eq_sub_sub, hg, ← sum_sub_distrib, Finset.mul_sum]
  exact sum_congr rfl fun j _ => by simp only [diff, map_sub, mul_sub, mul_assoc]

theorem bernstein_first (n : ℕ) (a : ℕ → ℝ) (x : ℝ) :
    HasDerivAt (blend (n+1) a) (((n:ℝ)+1) * blend n (diff a) x) x := by
  have h := (polySum (n+1) a).hasDerivAt x
  rw [evalSum, derivSum, eval_mul, eval_natCast, Nat.cast_succ] at h
  rw [← evalSum n]
  exact h

theorem bernstein_second (n : ℕ) (a : ℕ → ℝ) (x : ℝ) :
    HasDerivAt (deriv (blend (n+2) a))
      ((((n:ℝ)+2) * ((n:ℝ)+1)) * blend n (diff (diff a)) x) x := by
  rw [show deriv (blend (n+2) a) = _ from funext (fun y => (bernstein_first (n+1) a y).deriv),
    Nat.cast_succ, add_assoc, one_add_one_eq_two, mul_assoc]
  exact (bernstein_first n (diff a) x).const_mul _

theorem bernstein_affine (f : ℝ → ℝ) (x : ℝ) :
    bernstein 1 f x = (1-x) * f 0 + x * f 1 := by
  simp [bernstein, blend, sum_range_succ, bernsteinPolynomial]

private lemma weight (n j : ℕ) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    0 ≤ (bernsteinPolynomial ℝ n j).eval x := by
  simp only [bernsteinPolynomial, eval_mul, eval_natCast, eval_pow, eval_X, eval_sub, eval_one]
  exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hx.1 _))
    (pow_nonneg (sub_nonneg.mpr hx.2) _)

private lemma grid {n j : ℕ} (h : j ≤ n+1) : (j:ℝ) / ↑(n+1 : ℕ) ∈ Icc (0:ℝ) 1 := by
  exact ⟨by positivity, (div_le_one (by positivity)).mpr (by exact_mod_cast h)⟩

private lemma blendMono (n : ℕ) (a : ℕ → ℝ)
    (ha : ∀ j < n, a j ≤ a (j+1)) : MonotoneOn (blend n a) (Icc 0 1) := by
  cases n with
  | zero =>
    intro x _ y _ _
    simp [blend, bernsteinPolynomial]
  | succ n =>
    have d := bernstein_first n a
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
      (fun x _ => (d x).continuousAt.continuousWithinAt)
      (fun x _ => (d x).hasDerivWithinAt) ?_
    intro x hx
    exact mul_nonneg (by positivity) (sum_nonneg fun j hj =>
      smul_nonneg (weight n j (interior_subset hx)) (sub_nonneg.mpr (ha j (mem_range.mp hj))))

theorem bernstein_increasing (n : ℕ) (hn : 1 ≤ n) (f : ℝ → ℝ)
    (_hc : ContinuousOn f (Icc 0 1)) (hf : MonotoneOn f (Icc 0 1)) :
    MonotoneOn (bernstein n f) (Icc 0 1) := by
  obtain _ | n := n
  · omega
  apply blendMono
  intro j hj
  exact hf (grid (le_of_lt hj)) (grid hj)
    (div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ j) (by positivity))

theorem bernstein_decreasing (n : ℕ) (hn : 1 ≤ n) (f : ℝ → ℝ)
    (hc : ContinuousOn f (Icc 0 1)) (hf : AntitoneOn f (Icc 0 1)) :
    AntitoneOn (bernstein n f) (Icc 0 1) := by
  intro x hx y hy hxy
  have h := bernstein_increasing n hn (fun z => -f z) hc.neg
    (fun _ hu _ hv huv => neg_le_neg (hf hu hv huv)) hx hy hxy
  simpa [bernstein, blend, Finset.sum_neg_distrib] using h

theorem bernstein_convex (n : ℕ) (hn : 1 ≤ n) (f : ℝ → ℝ)
    (_hc : ContinuousOn f (Icc 0 1)) (hf : ConvexOn ℝ (Icc 0 1) f) :
    ConvexOn ℝ (Icc 0 1) (bernstein n f) := by
  obtain _ | n := n
  · omega
  let a := fun j : ℕ => f ((j:ℝ) / ↑(n+1 : ℕ))
  have hm : MonotoneOn (blend n (diff a)) (Icc 0 1) := by
    apply blendMono
    intro j hj
    have h := hf.2 (grid (n := n) (j := j) (by omega))
      (grid (n := n) (j := j+2) (by omega))
      (show (0:ℝ) ≤ 1/2 by norm_num) (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
    simp only [smul_eq_mul] at h
    rw [show (1/2:ℝ) * (↑j / ↑(n+1 : ℕ)) + 1/2 * (↑(j+2 : ℕ) / ↑(n+1 : ℕ)) =
      ↑(j+1 : ℕ) / ↑(n+1 : ℕ) by push_cast; ring] at h
    change a (j+1) ≤ 1/2 * a j + 1/2 * a (j+2) at h
    unfold diff
    linarith
  have d := bernstein_first n a
  change ConvexOn ℝ _ (blend (n+1) a)
  refine MonotoneOn.convexOn_of_deriv (convex_Icc _ _)
    (fun x _ => (d x).continuousAt.continuousWithinAt)
    (fun x _ => (d x).differentiableAt.differentiableWithinAt) ?_
  intro x hx y hy hxy
  rw [(d x).deriv, (d y).deriv]
  exact mul_le_mul_of_nonneg_left (hm (interior_subset hx) (interior_subset hy) hxy)
    (by positivity)

end JointExpansions.AN13
