import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace FourVolumeAnalysis.AN09

open Finset Real

/-- Finite summation by parts. Use the last weight as the lower bound
on the shorter prefix, then lower it using the full prefix inequality. -/
private lemma weighted_prefix (w d : ℕ → ℝ) (n : ℕ)
    (hw : AntitoneOn w (Set.Iio n))
    (hd : ∀ k ≤ n, 0 ≤ ∑ i ∈ range k, d i)
    (b : ℝ) (hb : ∀ i < n, b ≤ w i) :
    b * (∑ i ∈ range n, d i) ≤ ∑ i ∈ range n, w i * d i := by
  induction n generalizing b with
  | zero => simp
  | succ n ih =>
    refine (mul_le_mul_of_nonneg_right (hb n n.lt_succ_self) (hd _ le_rfl)).trans ?_
    rw [sum_range_succ, sum_range_succ, mul_add]
    apply add_le_add_left
    exact ih (hw.mono (Set.Iio_subset_Iio n.le_succ))
      (fun k hk => hd k (hk.trans n.le_succ)) (w n)
      (fun i hi => hw (hi.trans n.lt_succ_self) n.lt_succ_self hi.le)

private lemma exp_tangent (a b : ℝ) : exp a * (b - a) ≤ exp b - exp a := by
  have h := mul_le_mul_of_nonneg_left (add_one_le_exp (b - a)) (exp_pos a).le
  rw [← exp_add, show a + (b - a) = b by ring] at h
  linarith

theorem logMajorization (n : ℕ) (x y : ℕ → ℝ)
    (hx : AntitoneOn x (Set.Iio n)) (_hy : AntitoneOn y (Set.Iio n))
    (px : ∀ i < n, 0 < x i) (py : ∀ i < n, 0 < y i)
    (hp : ∀ k ≤ n, ∏ i ∈ range k, x i ≤ ∏ i ∈ range k, y i)
    (r : ℝ) (hr : 0 < r) :
    ∑ i ∈ range n, x i ^ r ≤ ∑ i ∈ range n, y i ^ r := by
  let d := fun i => log (y i) * r - log (x i) * r
  have hd : ∀ k ≤ n, 0 ≤ ∑ i ∈ range k, d i := by
    intro k hk
    have X : ∀ i ∈ range k, 0 < x i := fun i hi => px i ((mem_range.mp hi).trans_le hk)
    have Y : ∀ i ∈ range k, 0 < y i := fun i hi => py i ((mem_range.mp hi).trans_le hk)
    have h := log_le_log (prod_pos X) (hp k hk)
    rw [log_prod (fun i hi => (X i hi).ne'), log_prod (fun i hi => (Y i hi).ne')] at h
    unfold d
    rw [sum_sub_distrib, ← sum_mul, ← sum_mul]
    exact sub_nonneg.mpr (mul_le_mul_of_nonneg_right h hr.le)
  have hw : AntitoneOn (fun i => x i ^ r) (Set.Iio n) :=
    fun i hi j hj hij => rpow_le_rpow (px j hj).le (hx hi hj hij) hr.le
  have h := weighted_prefix _ _ n hw hd 0 (fun i hi => rpow_nonneg (px i hi).le r)
  rw [zero_mul] at h
  apply sub_nonneg.mp
  rw [← sum_sub_distrib]
  refine h.trans (sum_le_sum ?_)
  intro i hi
  rw [rpow_def_of_pos (px i (mem_range.mp hi)), rpow_def_of_pos (py i (mem_range.mp hi))]
  exact exp_tangent _ _

end FourVolumeAnalysis.AN09
