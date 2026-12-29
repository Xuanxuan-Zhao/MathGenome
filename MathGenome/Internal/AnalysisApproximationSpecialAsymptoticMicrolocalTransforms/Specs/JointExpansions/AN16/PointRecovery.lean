import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.DampedKernels

open MeasureTheory Filter
open scoped Topology
namespace JointExpansions.AN16.Expected

def pointRecovery : Prop :=
  ∀ (g : ℝ → ℂ) (hg : Integrable g) (u : ℝ) (ℓ : ℂ), HasLebesgueValue g u ℓ →
    Tendsto (fun ε => abelInverse g hg ε u) (𝓝[>] 0) (𝓝 ℓ) ∧
    Tendsto (fun ε => gaussianInverse g hg ε u) (𝓝[>] 0) (𝓝 ℓ)

end JointExpansions.AN16.Expected
