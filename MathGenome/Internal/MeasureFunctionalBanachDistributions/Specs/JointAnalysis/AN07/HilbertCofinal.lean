import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.SummingLinks
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.HilbertGauges

open scoped lp
namespace JointAnalysis.AN07.HilbertCofinal.Spec
open TensorTopologySpec

def Cofinal : Prop :=
  ∀ {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [TopologicalSpace E] [IsTopologicalAddGroup E],
    topology true 𝕜 E ℓ¹(ℕ, 𝕜) = topology false 𝕜 E ℓ¹(ℕ, 𝕜) →
    ∀ p : Seminorm 𝕜 E, Continuous p →
      ∃ r : Seminorm 𝕜 E, HilbertGauges.Spec.HilbertianValue r ∧ p ≤ r

end JointAnalysis.AN07.HilbertCofinal.Spec
