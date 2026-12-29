import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN15.C04_SECULAR
import Mathlib.Tactic.Ring

namespace JointExpansions.AN15.Secular
open Complex

private theorem phase (ε t : ℝ) :
    solution ε t = exp (I * t) * exp (I * (ε * t : ℝ)) := by
  rw [solution, ← exp_add, ofReal_mul]
  congr 1
  ring

private theorem phaseNorm (t : ℝ) : ‖exp (I * t)‖ = 1 := by
  rw [mul_comm, norm_exp_ofReal_mul_I]

private theorem error (ε t : ℝ) :
    ‖solution ε t - firstOrder ε t‖ =
      ‖exp (I * (ε * t : ℝ)) - 1 - I * (ε * t : ℝ)‖ := by
  rw [phase, firstOrder, ← mul_sub, norm_mul, phaseNorm, one_mul, sub_add_eq_sub_sub]

theorem secularTerm : statement := by
  refine ⟨?_, phase, ?_, ?_⟩
  · intro ε
    refine ⟨by simp [solution], ?_⟩
    intro t
    have h := ((hasDerivAt_id' (t : ℂ)).const_mul (I * (1 + (ε : ℂ)))).cexp.comp_ofReal
    simpa only [solution, mul_one, mul_comm (exp _)] using! h
  · intro T hT ε hε hsmall t ht
    have hbound : ‖I * (ε * t : ℝ)‖ ≤ ε * T := by
      rw [norm_mul, norm_I, one_mul, norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos hε]
      exact mul_le_mul_of_nonneg_left ht hε.le
    rw [error]
    calc
      _ ≤ ‖I * (ε * t : ℝ)‖ ^ 2 :=
        norm_exp_sub_one_sub_id_le (hbound.trans ((le_div_iff₀ hT).mp hsmall))
      _ ≤ (ε * T) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hbound 2
      _ = T ^ 2 * ε ^ 2 := by ring
  · intro c hc
    constructor
    · have h : 1 < ‖1 + I * c‖ := by
        have hi : (1 + I * c).im ≠ 0 := by simp [hc.ne']
        simpa using abs_re_lt_norm.mpr hi
      rw [← sub_add_eq_sub_sub, norm_pos_iff, sub_ne_zero]
      exact fun he => (ne_of_lt h) ((phaseNorm c).symm.trans (congrArg norm he))
    · intro ε hε
      rw [error, mul_div_cancel₀ _ hε.ne']
end JointExpansions.AN15.Secular
