import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.HilbertGauges
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.NuclearCofinal

namespace JointAnalysis.AN07.NuclearHilbertLinks.Spec
open HilbertGauges.Spec

/-- The cofinal family and the links used in the proof of AN07-D01-17. -/
def CofinalLinks : Prop :=
  ∀ {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [Module ℝ E] [IsScalarTower ℝ 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul 𝕜 E] [LocallyConvexSpace ℝ E] [T2Space E],
    D01_10.Spec.NuclearSpaceValue 𝕜 E →
    (∀ p : Seminorm 𝕜 E, Continuous p →
      ∃ q : Seminorm 𝕜 E, HilbertianValue q ∧ p ≤ q) ∧
    (∀ p : Seminorm 𝕜 E, HilbertianValue p →
      ∃ q : Seminorm 𝕜 E, HilbertianValue q ∧ ∃ h : p ≤ q, NuclearCofinal.Spec.Link h)

end JointAnalysis.AN07.NuclearHilbertLinks.Spec
