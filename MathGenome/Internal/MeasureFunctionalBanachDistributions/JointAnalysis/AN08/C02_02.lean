import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.C02_02
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.DualFormula
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.P1.UniformSmoothDuality

namespace JointAnalysis.AN08.Moduli
open ExpandedFA.P1
universe u v

theorem moduliDuality : Spec.moduliDuality.{u,v} :=
  ⟨dualFormula, UniformSmoothDuality.uniformlyConvex_iff_dual_uniformlySmooth,
    UniformSmoothDuality.uniformlySmooth_iff_dual_uniformlyConvex⟩

theorem sphereNormDerivative : Spec.sphereNormDerivative.{u,v} := by
  intro 𝕜 E _ _ _ hs
  let : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ 𝕜 E
  obtain ⟨f, hf, _⟩ := UniformSmoothDuality.uniformly_continuous_norming_map 𝕜 E hs
  refine ⟨f, hf, ?_, ?_, ?_⟩
  · intro x h
    exact UniformFrechetNorm.support_remainder (x : E) h x.property (f x) (hf x).1 (hf x).2.1
  · intro x
    exact UniformFrechetNorm.norm_derivative_formula 𝕜 E hs x (f x)
      x.property (hf x).1 (hf x).2.1
  · intro ε hε
    obtain ⟨δ, hδ, bound⟩ := UniformFrechetNorm.uniform_support_remainder
      (𝕜 := 𝕜) (E := E) hs hε
    exact ⟨δ, hδ, fun x h hh => bound x h (f x) x.property (hf x).1 (hf x).2.1 hh⟩

end JointAnalysis.AN08.Moduli
