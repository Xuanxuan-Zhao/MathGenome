import MathGenome.Internal.LocalUniformity.LocalUniformity2026.CubeData
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.CubePhase

namespace LocalUniformity.CubePhase

noncomputable section

abbrev phase : CubePhaseSpec.phaseType := CubePhaseSpec.phase
abbrev oscillation : CubePhaseSpec.oscillationType := CubePhaseSpec.oscillation
abbrev realFactor : CubePhaseSpec.realFactorType := CubePhaseSpec.realFactor

theorem continuousOn_phase : CubePhaseSpec.continuousPhaseStatement := by
  intro j N c X hX hc τ
  unfold CubePhaseSpec.phase
  refine continuousOn_const.mul (continuousOn_finsetSum _ fun ω _ => ?_)
  refine continuousOn_const.mul ?_
  intro x hx
  have ha : (0 : ℝ) ≤ (CubeSpec.position c.1 c.2 ω : ℤ) := by
    exact_mod_cast (zero_le_one.trans ((CubeData.mem_cubes.mp hc) ω).1)
  have hlog : 0 < x + (CubeSpec.position c.1 c.2 ω : ℤ) :=
    add_pos_of_pos_of_nonneg (hX.trans_le hx.1) ha
  have harg : Continuous (fun y : ℝ => y + (CubeSpec.position c.1 c.2 ω : ℤ)) :=
    continuous_id.add continuous_const
  exact ((Real.continuousAt_log hlog.ne').comp_of_eq
    (harg.continuousAt (x := x)) rfl).continuousWithinAt

theorem continuousOn_oscillation : CubePhaseSpec.continuousOscillationStatement := by
  intro j N c X hX hc τ
  have hphase := continuousOn_phase hX hc τ
  exact Complex.continuous_exp.comp_continuousOn
    (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hphase))

theorem norm_realFactor_le_one : CubePhaseSpec.normRealFactorStatement := by
  intro j N c X hX hc τ
  have hbound : ‖∫ x in X..2 * X, oscillation τ c x‖ ≤ X := by
    calc
      _ ≤ 1 * |2 * X - X| :=
        intervalIntegral.norm_integral_le_of_norm_le_const fun x _ =>
          (Complex.norm_exp_I_mul_ofReal (phase τ c x)).le
      _ = X := by rw [two_mul, add_sub_cancel_right, abs_of_pos hX, one_mul]
  unfold CubePhaseSpec.realFactor
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hX]
  calc
    _ ≤ X⁻¹ * X := mul_le_mul_of_nonneg_left hbound (inv_nonneg.mpr hX.le)
    _ = 1 := inv_mul_cancel₀ hX.ne'

end

end LocalUniformity.CubePhase
