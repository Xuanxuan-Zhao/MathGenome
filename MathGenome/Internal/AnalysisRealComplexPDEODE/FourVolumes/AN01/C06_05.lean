import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN01.C06_05

open Filter SingleVariableAnalysis
open scoped Topology ContDiff
namespace FourVolumes.AN01.SmoothAbs

private lemma step_pos (k : ℕ) : 0 < step k := by
  unfold step
  positivity

private lemma step_limit : Tendsto step atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

private lemma rad_pos (k : ℕ) (x : ℝ) : 0 < x ^ 2 + step k ^ 2 :=
  add_pos_of_nonneg_of_pos (sq_nonneg _) (pow_pos (step_pos k) _)

private lemma bounds (k : ℕ) (x : ℝ) :
    0 ≤ approxAbs k x - |x| ∧ approxAbs k x - |x| ≤ step k := by
  unfold approxAbs
  constructor
  · apply sub_nonneg.mpr
    rw [Real.le_sqrt (abs_nonneg _) (rad_pos k x).le, sq_abs]
    exact le_add_of_nonneg_right (sq_nonneg _)
  · rw [sub_le_iff_le_add, Real.sqrt_le_iff]
    exact ⟨add_nonneg (step_pos k).le (abs_nonneg _), by
      nlinarith [sq_abs x, mul_nonneg (step_pos k).le (abs_nonneg x)]⟩

private lemma derivative (k : ℕ) (x : ℝ) :
    HasDerivAt (approxAbs k) (x / approxAbs k x) x := by
  have h : HasDerivAt (fun y : ℝ => y ^ 2 + step k ^ 2) (2 * x) x := by
    simpa using ((hasDerivAt_id' x).pow 2).add_const (step k ^ 2)
  unfold approxAbs
  simpa only [approxAbs, mul_div_mul_left _ _ (two_ne_zero : (2 : ℝ) ≠ 0)]
    using h.sqrt (rad_pos k x).ne'

private lemma moving (k : ℕ) :
    deriv (approxAbs k) 0 = 0 ∧ deriv (approxAbs k) (step k) = 1 / √2 := by
  rw [(derivative k 0).deriv, zero_div, (derivative k _).deriv]
  refine ⟨rfl, ?_⟩
  unfold approxAbs
  rw [← two_mul, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2),
    Real.sqrt_sq (step_pos k).le]
  have hk := step_pos k
  field_simp

private lemma pointwise (x : ℝ) :
    Tendsto (fun k => deriv (approxAbs k) x) atTop (𝓝 (Real.sign x)) := by
  by_cases hx : x = 0
  · subst x
    simp only [fun k => (moving k).1, Real.sign_zero]
    exact tendsto_const_nhds
  have h : Tendsto (fun k => approxAbs k x) atTop (𝓝 |x|) := by
    rw [← Real.sqrt_sq_eq_abs x]
    simpa only [zero_pow (by decide : 2 ≠ 0), add_zero, approxAbs] using
      ((tendsto_const_nhds (x := x ^ 2)).add (step_limit.pow 2)).sqrt
  have e : Real.sign x = x / |x| := by
    rcases lt_or_gt_of_ne hx with hn | hp
    · rw [Real.sign_of_neg hn, abs_of_neg hn, div_neg, div_self hx]
    · rw [Real.sign_of_pos hp, abs_of_pos hp, div_self hx]
  simp only [fun k => (derivative k x).deriv, e]
  exact tendsto_const_nhds.div h (abs_ne_zero.mpr hx)

theorem exampleResult : Specs.FourVolumes.AN01.SmoothAbs.exampleResult := by
  refine ⟨?_, bounds, ?_, derivative, ?_, pointwise, ?_, ?_,
    not_differentiableAt_abs_zero, step_limit, moving, ?_⟩
  · intro k
    exact ((contDiff_id.pow 2).add contDiff_const).sqrt fun x => (rad_pos k x).ne'
  · intro ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.1 (step_limit.eventually (gt_mem_nhds hε))
    refine ⟨N, fun k hk x => ?_⟩
    rw [abs_of_nonneg (bounds k x.val).1]
    exact lt_of_le_of_lt (bounds k x.val).2 (hN k hk)
  · intro k x
    have hp : 0 < approxAbs k x := Real.sqrt_pos.2 (rad_pos k x)
    rw [(derivative k x).deriv, abs_div, abs_of_pos hp, div_le_one hp]
    exact sub_nonneg.mp (bounds k x).1
  · exact (hasDerivWithinAt_neg _ _).congr_of_mem (fun _ h => abs_of_nonpos h) Set.self_mem_Iic
  · exact (hasDerivWithinAt_id _ _).congr_of_mem (fun _ h => abs_of_nonneg h) Set.self_mem_Ici
  · intro he
    have hp : (0 : ℝ) < 1 / √2 := by positivity
    obtain ⟨δ, hδ, hd⟩ := he _ hp
    obtain ⟨k, hk⟩ := (step_limit.eventually (gt_mem_nhds hδ)).exists
    have hm : step k ∈ Set.Icc (-1 : ℝ) 1 := by
      refine ⟨by linarith [step_pos k], ?_⟩
      unfold step
      exact div_le_one_of_le₀ (by simp) (by positivity)
    have h := hd k (step k) hm 0 (by simp) (by
      rw [sub_zero, abs_of_pos (step_pos k)]
      exact hk)
    rw [(moving k).1, (moving k).2, sub_zero, abs_of_pos hp] at h
    exact lt_irrefl _ h

end FourVolumes.AN01.SmoothAbs
