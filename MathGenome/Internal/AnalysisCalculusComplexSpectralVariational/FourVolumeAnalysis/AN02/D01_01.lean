import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN02.D01_01
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.Differential.InverseFunction
import Mathlib.Analysis.Normed.Operator.Banach

namespace FourVolumeAnalysis.AN02

theorem banach_inverse_function : Specs.FourVolumeAnalysis.AN02.banach_inverse_function := by
  intro X Y _ _ _ _ _ _ U F a hU ha hF hb
  let A := ContinuousLinearEquiv.ofBijective (fderiv ℝ F a)
    (LinearMap.ker_eq_bot.mpr hb.1) (LinearMap.range_eq_top.mpr hb.2)
  have hA : HasFDerivAt F (A : X →L[ℝ] Y) a := by
    unfold A
    rw [ContinuousLinearEquiv.coe_ofBijective]
    exact ((hF.contDiffAt (hU.mem_nhds ha)).differentiableAt one_ne_zero).hasFDerivAt
  obtain ⟨e, he, has, hs, hat, hc, hl, hr, hd, _, _, hk⟩ :=
    ExpandedFA.Differential.InverseFunction.inverse_function ℝ X Y U hU F hF a ha A hA
  refine ⟨e, he, has, hs, hat, hl, hr, hc, ?_, fun y hy => (hd y hy).2.2, hk⟩
  intro x hx
  have ht : F x ∈ e.target := he ▸ e.map_source hx
  simpa only [hl x hx] using (hd (F x) ht).1

end FourVolumeAnalysis.AN02
