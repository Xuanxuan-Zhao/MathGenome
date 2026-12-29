import MathGenome.Internal.NotesSupplements057.Specs.NotesR057.D03.U156.Main
import MathGenome.Internal.SingleVariableAnalysis.SingleVariableAnalysis.Ch08.Continuous
import MathGenome.Internal.SingleVariableAnalysis.SingleVariableAnalysis.Ch09.FtcSecond
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

namespace NotesR057.D03.U156
open SingleVariableAnalysis SingleVariableAnalysis.Riemann

/-- R057-D03-156. One turn of the exponential has zero integral but never vanishes. -/
theorem complex_mean_counterexample : Specs.NotesR057.D03.U156.complexMeanCounterexample := by
  unfold Specs.NotesR057.D03.U156.complexMeanCounterexample
  intro b f g
  have hb : 0 < b := mul_pos two_pos Real.pi_pos
  have hf : Continuous f := by unfold f; fun_prop
  have hn (t : ℝ) : ‖f t‖ = 1 := Complex.norm_exp_ofReal_mul_I t
  have hg : RealIntegrable g 0 b := by
    apply real_continuous_integrable g hb.le
    intro x _
    exact (relativeContinuousAt_within_iff g _ x).mpr continuousWithinAt_const
  have hfg : ComplexIntegrable (fun t => f t * (g t : ℂ)) 0 b := by
    apply complex_continuous_integrable _ hb.le
    intro x _
    apply (relativeContinuousAt_within_iff _ _ x).mpr
    simpa only [g, Complex.ofReal_one, mul_one] using hf.continuousWithinAt (x := x)
  have hw : realIntegral g hg = b := by
    exact (real_ftc_second id g 0 b hb.le continuousOn_id
      (fun x _ => hasDerivAt_id x) hg).trans (sub_zero b)
  let F := fun t : ℝ => f t / Complex.I
  have hd (x : ℝ) : HasDerivAt F (f x * (g x : ℂ)) x := by
    have h := ((((hasDerivAt_id' x).ofReal_comp).mul_const Complex.I).cexp).div_const Complex.I
    simpa only [F, f, g, Complex.ofReal_one, one_mul, mul_one,
      mul_div_cancel_right₀ _ Complex.I_ne_zero] using h
  have hz : complexIntegral _ hfg = 0 := by
    refine (complex_ftc_second F _ 0 b hb.le (hf.div_const _).continuousOn
      (fun x _ => hd x) hfg).trans ?_
    simp [F, f, b, Complex.exp_two_pi_mul_I]
  refine ⟨hf.continuousOn, hn, fun _ _ => zero_le_one, hg, hfg, hw, hz, ?_⟩
  rintro ⟨c, _, he⟩
  have hc : f c ≠ 0 := norm_ne_zero_iff.mp ((hn c).trans_ne one_ne_zero)
  exact (mul_ne_zero hc (Complex.ofReal_ne_zero.mpr (hw.trans_ne hb.ne'))) (he.symm.trans hz)

end NotesR057.D03.U156
