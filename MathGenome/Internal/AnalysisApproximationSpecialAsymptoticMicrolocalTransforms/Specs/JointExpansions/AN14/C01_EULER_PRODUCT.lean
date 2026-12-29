import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.GammaProduct
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.EulerCompact
import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma

open Filter Complex Finset
open scoped Topology
namespace JointExpansions.AN14.Specs

/-- The digamma series is expressed by convergence of its ordinary partial sums. -/
def eulerProductDigamma : Prop :=
  harmonic_limit ∧ GammaSeq_uniformOn_compact ∧ Gamma_product ∧
  (∀ z : ℂ, (∀ n : ℕ, z ≠ -(n : ℂ)) →
    Tendsto (fun n : ℕ => -(Real.eulerMascheroniConstant : ℂ) +
      ∑ k ∈ range n, ((k + 1 : ℂ)⁻¹ - (k + z)⁻¹)) atTop (𝓝 (digamma z)) ∧
    digamma (z + 1) = digamma z + z⁻¹) ∧
  digamma 1 = -(Real.eulerMascheroniConstant : ℂ)

end JointExpansions.AN14.Specs
