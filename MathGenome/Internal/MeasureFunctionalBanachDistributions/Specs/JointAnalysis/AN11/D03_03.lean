import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.WaveClosed
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.SingularProjection
import MathGenome.Internal.FourierSobolev.P102.U4.DistributionOperations

namespace JointAnalysis.AN11.Expected
open P102.U4 TopologicalSpace

def singularSupportAndPseudolocality : Prop :=
  wavefrontSet_isClosed ∧ wavefrontSet_conic ∧ singularProjection ∧
  ∀ {d : ℕ} {Ω : Opens (Space d)} (u : DistributionSpace ℂ Ω),
    (∀ a : SmoothCoefficient ℂ Ω,
      wavefrontSetValue (distributionMultiplier a u) ⊆ wavefrontSetValue u) ∧
    (∀ (ι : Type) [Fintype ι] (a : ι → SmoothCoefficient ℂ Ω) (α : ι → MultiIndex d),
      wavefrontSetValue (∑ j, distributionMultiplier (a j) (distributionPartial (α j) u)) ⊆
        wavefrontSetValue u)

end JointAnalysis.AN11.Expected
