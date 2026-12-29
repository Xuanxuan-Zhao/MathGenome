import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.C01_02
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN16.LaplaceInterior
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN16.WeightCoordinates
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma

open MeasureTheory Set Filter
open scoped FourierTransform Real Topology

namespace JointExpansions.AN16

theorem absoluteLaplaceConvergence : Expected.absoluteLaplaceConvergence := by
  refine ⟨laplaceInterior, ?_⟩
  intro f c hm hc
  let g := (Ioi 0).indicator (laplaceWeight c f)
  have hg : Integrable g := (integrable_indicator_iff measurableSet_Ioi).2 hc
  have hmem : LaplaceMem c 1 f :=
    ⟨le_rfl, by simp, hm, memLp_one_iff_integrable.mpr hc⟩
  have line (τ : ℝ) : laplace f (c + Complex.I*τ) = 𝓕 g (τ / (2*π)) :=
    (laplaceFourierLine c τ f hmem).trans (fourierScale g τ)
  refine ⟨hg, ?_, ?_⟩
  · intro τ
    refine ⟨absoluteLaplace f (c + Complex.I*τ) (by simpa using hmem),
      laplaceFourierLine c τ f hmem, ?_⟩
    rw [line, ← zeroExtension, eLpNorm_one_eq_lintegral_enorm hg.aestronglyMeasurable,
      ← integral_norm_eq_lintegral_enorm hg.aestronglyMeasurable]
    exact Real.norm_fourier_le_integral_norm g _
  · let e := Homeomorph.mulRight₀ (2 * π)⁻¹ (by positivity)
    have he : Tendsto e (cocompact ℝ) (cocompact ℝ) := e.map_cocompact.le
    simp_rw [line, div_eq_mul_inv]
    exact (Real.zero_at_infty_fourier g).comp he

end JointExpansions.AN16
