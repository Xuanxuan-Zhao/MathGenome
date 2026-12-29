import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.SplineDerivative
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.SplineLimit
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Tactic.LinearCombination
import Batteries.Tactic.OpenPrivate

noncomputable section
namespace JointExpansions.AN13
open Filter Topology Polynomial Set SplineLimit
open private atKnot ordered from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.SplineLimit

private theorem strict_piece (t : List ℝ) (ht : t.Pairwise (· < ·)) (j : ℕ) (x : ℝ)
    (r i : ℕ) (hi : i+r+2 < t.length) :
    (derivative (piece t j (r+1) i)).eval x =
      ((r+1 : ℕ) : ℝ) * ((piece t j r i).eval x / (knot t (i+r+1) - knot t i) -
        (piece t j r (i+1)).eval x / (knot t (i+r+2) - knot t (i+1))) := by
  have nz (a b : ℕ) (hab : a < b) (hb : b < t.length) :
      (knot t b - knot t a) * (knot t b - knot t a)⁻¹ = 1 := by
    apply mul_inv_cancel₀
    rw [atKnot hb, atKnot (hab.trans hb)]
    exact sub_ne_zero.mpr (ne_of_gt (List.pairwise_iff_getElem.mp ht a b _ _ hab))
  induction r generalizing i with
  | zero =>
    simp only [piece, apply_ite derivative, derivative_one, derivative_zero, ite_self,
      derivative_mul, derivative_add, derivative_sub, derivative_X, derivative_C,
      eval_add, eval_sub, eval_mul, eval_X, eval_C, eval_one, eval_zero, Nat.cast_zero,
      Nat.cast_add, Nat.cast_one, div_eq_mul_inv]
    ring
  | succ r ih =>
    rw [piece]
    simp only [derivative_mul, derivative_add, derivative_sub, derivative_X, derivative_C,
      eval_add, eval_sub, eval_mul, eval_X, eval_C, eval_one, eval_zero]
    rw [ih i (by omega), ih (i+1) (by omega)]
    simp only [piece, eval_add, eval_sub, eval_mul, eval_X, eval_C,
      Nat.cast_succ, div_eq_mul_inv, Nat.add_assoc, Nat.one_add]
    have hl := nz i (i+r+2) (by omega) (by omega)
    have hr := nz (i+1) (i+r+3) (by omega) (by omega)
    linear_combination ((r : ℝ) + 1) * (piece t j r (i+1)).eval x *
      (knot t (i+r+2) - knot t (i+1))⁻¹ * (hr - hl)

theorem bspline_hasDerivAt : splineDerivativeSpec := by
  intro t j r i ht hj hi x hx
  unfold validIndex at hi
  obtain ⟨T,hT,_⟩ := prove_perturbation t 0 (knot t 0) ht (Nat.zero_le _)
    (by intros; omega) (fun _ hk hl => ordered ht hk hl)
  have child (l : ℕ) (hl : l+r+1 < t.length) :
      Tendsto (fun n => (piece (T n) j r l).eval x /
        (knot (T n) (l+r+1) - knot (T n) l)) atTop
        (𝓝 (bspline t r l x / (knot t (l+r+1) - knot t l))) := by
    have h := prove_convergence t T j r l x x ht hT hj hl hx.1 le_rfl hx.2
    by_cases he : knot t l = knot t (l+r+1)
    · rw [he, sub_self, div_zero]
      apply tendsto_const_nhds.congr'
      filter_upwards [h.2.1 he] with n hn
      simp [hn.2]
    rw [← (prove_represents t j r l ht hj hl).2 x hx]
    exact ((h.2.2 0).2.tendsto_at (left_mem_Icc.mpr le_rfl)).div
      ((hT.2 _ hl).sub (hT.2 l (by omega))) (sub_ne_zero.mpr (Ne.symm he))
  have right := child (i+1) (by omega)
  rw [show i+1+r+1 = i+r+2 by omega] at right
  have rhs := (tendsto_const_nhds (x := ((r+1 : ℕ) : ℝ))).mul
    ((child i (by omega)).sub right)
  have lhs := ((prove_convergence t T j (r+1) i x x ht hT hj hi hx.1 le_rfl hx.2).2.2
    1).2.tendsto_at (left_mem_Icc.mpr le_rfl)
  have eq := tendsto_nhds_unique (lhs.congr (fun n =>
    strict_piece (T n) (hT.1 n).2 j x r i (by rw [(hT.1 n).1]; omega))) rhs
  rw [← eq]
  apply ((piece t j (r+1) i).hasDerivAt x).congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
  exact ((prove_represents t j (r+1) i ht hj hi).2 y hy).symm

end JointExpansions.AN13
