import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN02.C01_01
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN02.C01_07
import MathGenome.Internal.MultivariableAnalysis.D04.C02.DerivativeCounterexamples

open Filter Topology Set D04.DerivativeExamples

namespace FourVolumeAnalysis.AN02

theorem directional_convergence_nonuniform :
  let w : EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun p => p 0 ^ 3 * p 1 / (p 0 ^ 4 + p 1 ^ 2)
  w 0 = 0 ∧ ContinuousAt w 0 ∧
    (∀ v, Tendsto (fun t : ℝ => t⁻¹ • (w (0 + t • v) - w 0)) (𝓝[≠] 0) (𝓝 0)) ∧
    ¬ DifferentiableAt ℝ w 0 := by
  refine ⟨w_zero, w_continuous.continuousAt, ?_, ?_⟩
  · intro v
    exact (hasDirectionalDerivative_iff w 0 v 0).mp (w_directions v)
  · intro h
    exact w_not_differentiable
      ((D04.totalDifferentiableAt_iff_differentiableAt univ w 0 isOpen_univ (mem_univ _)).mpr h)

end FourVolumeAnalysis.AN02
