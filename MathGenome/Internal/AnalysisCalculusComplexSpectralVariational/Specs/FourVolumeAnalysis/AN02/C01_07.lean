import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN02.C01_01

open Filter Topology

namespace Specs.FourVolumeAnalysis.AN02

def directional_convergence_nonuniform : Prop :=
  let w : EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun p => p 0 ^ 3 * p 1 / (p 0 ^ 4 + p 1 ^ 2)
  w 0 = 0 ∧ ContinuousAt w 0 ∧
    (∀ v, Tendsto (fun t : ℝ => t⁻¹ • (w (0 + t • v) - w 0)) (𝓝[≠] 0) (𝓝 0)) ∧
    ¬ DifferentiableAt ℝ w 0

end Specs.FourVolumeAnalysis.AN02
