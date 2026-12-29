import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN15.C01_EXAMPLES
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Linarith

open Filter Set Real
open scoped Topology ContDiff
namespace JointExpansions.AN15

private theorem phaseDerivative (h : ℝ) (hh : 0 < h) (n : ℕ)
    (he : exp (2 / h) = n * (2 * π)) :
    deriv (fun x : ℝ => exp (-1 / x) * sin (exp (2 / x))) h =
      -(2 * (h⁻¹)^2 * exp (1 / h)) := by
  have d (a : ℝ) : HasDerivAt (fun x : ℝ => a / x) (-a / h^2) h := by
    simpa using (hasDerivAt_const h a).fun_div (hasDerivAt_id' h) hh.ne'
  have hs : sin (exp (2 / h)) = 0 := by
    simpa [he] using sin_nat_mul_two_pi_sub 0 n
  have hc : cos (exp (2 / h)) = 1 := he ▸ cos_nat_mul_two_pi n
  have hm : exp (-1 / h) * exp (2 / h) = exp (1 / h) := by
    rw [← exp_add]
    congr 1
    ring
  rw [((d (-1)).exp.fun_mul (d 2).exp.sin).deriv, hs, hc, ← hm]
  ring

theorem differentiationObstruction :
  let F := fun h : ℝ => exp (-1 / h) * sin (exp (2 / h))
  ContDiffOn ℝ ∞ F (Ioi 0) ∧
  HasExpansion (fun h (_ : Unit) => F h) (fun _ _ => (0 : ℝ)) (fun j h => h ^ j) ∧
  ∀ δ : ℝ, 0 < δ → ∀ M : ℝ, ∃ h ∈ Ioo 0 δ, M < |deriv F h|
    := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · have smooth (a : ℝ) : ContDiffOn ℝ ∞ (fun h : ℝ => a / h) (Ioi 0) :=
      contDiffOn_const.div contDiffOn_id (fun _ hx => (mem_Ioi.mp hx).ne')
    exact (smooth (-1)).exp.mul (smooth 2).exp.sin
  · have he := exponentialExpansion 1 1 one_pos one_pos
    simp only [rpow_one] at he
    refine ⟨he.1, he.2.1, fun N => ?_⟩
    have hn := he.2.2 N
    simp only [smul_zero, Finset.sum_const_zero, sub_zero] at hn ⊢
    refine ⟨hn.1, tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hn.2
      (Eventually.of_forall fun _ => bot_le) ?_⟩
    apply Eventually.of_forall
    intro h
    apply ENNReal.div_le_div_right
    simp only [uniformNorm, iSup_unique, Real.norm_eq_abs, abs_mul]
    apply ENNReal.ofReal_le_ofReal
    exact mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _)
  · intro δ hδ M
    have ht : Tendsto (fun n : ℕ => log (n * (2 * π))) atTop atTop :=
      tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity))
    obtain ⟨n, hn, hl, hd⟩ := ((eventually_ge_atTop (1 : ℕ)).and
      ((ht.eventually (eventually_gt_atTop (2 * (|M| + 1)))).and
      ((ht.const_div_atTop 2).eventually (gt_mem_nhds hδ)))).exists
    let h := 2 / log (n * (2 * π))
    have lp : 0 < log (n * (2 * π)) := lt_trans (by positivity) hl
    have hp : 0 < h := by unfold h; positivity
    refine ⟨h, ⟨hp, hd⟩, ?_⟩
    have he : exp (2 / h) = n * (2 * π) := by
      unfold h
      rw [div_div_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), exp_log (by positivity)]
    rw [phaseDerivative h hp n he, abs_neg, abs_of_pos (by positivity)]
    have hi : |M| + 1 < h⁻¹ := by
      unfold h
      rw [inv_div]
      linarith
    apply lt_of_lt_of_le _ (le_mul_of_one_le_right (by positivity)
      (one_le_exp (by positivity : 0 ≤ 1 / h)))
    nlinarith [le_abs_self M, sq_nonneg (h⁻¹ - 1)]

end JointExpansions.AN15
