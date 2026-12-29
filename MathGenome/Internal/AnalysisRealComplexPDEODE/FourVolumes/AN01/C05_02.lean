import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN01.Darboux
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN01.C05_02
import MathGenome.SingleVariableAnalysis.IntegrationFormulas
import Mathlib.Analysis.Calculus.Deriv.Slope

namespace FourVolumes.AN01
open SingleVariableAnalysis Set

private theorem increment_to_derivWithin {F : ℝ → ℝ} {L a : ℝ} {s : Set ℝ}
    (h : HasRealIncrementDerivativeWithin F L s a) :
    HasDerivWithinAt F L s a := by
  rw [hasDerivWithinAt_iff_tendsto_slope, Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hd⟩ := (withinDerivative_epsilon_iff F L s a).mp h ε hε
  refine ⟨δ, hδ, ?_⟩
  intro y hy hyδ
  have hne : y ≠ a := hy.2
  rw [Real.dist_eq] at hyδ
  have he := hd (y - a) (by simpa only [add_sub_cancel] using hy.1)
    (abs_pos.mpr (sub_ne_zero.mpr hne)) hyδ
  simpa only [dist_eq_norm, slope_def_module, RealIncrementQuotient, add_sub_cancel] using he

theorem fundamentalAccumulation :
    Specs.FourVolumes.AN01.C05_02.fundamentalAccumulation := by
  intro f a b hf
  refine ⟨Riemann.real_accumulation_exists f hf, ?_⟩
  intro F hF
  refine ⟨?_, Riemann.real_ftc_first_interior f F hf hF, ?_, ?_⟩
  · intro x hx y hy
    obtain ⟨H, bound, _⟩ := Riemann.real_accumulation f hf
    obtain ⟨_, hxF⟩ := hF x hx
    obtain ⟨_, hyF⟩ := hF y hy
    rw [hxF, hyF]
    simpa only [Real.norm_eq_abs] using bound ⟨x, hx⟩ ⟨y, hy⟩
  · intro hab hc
    exact increment_to_derivWithin (Riemann.real_ftc_first_leftEndpoint f F hab hf hF hc)
  · intro hab hc
    exact increment_to_derivWithin (Riemann.real_ftc_first_rightEndpoint f F hab hf hF hc)

end FourVolumes.AN01
