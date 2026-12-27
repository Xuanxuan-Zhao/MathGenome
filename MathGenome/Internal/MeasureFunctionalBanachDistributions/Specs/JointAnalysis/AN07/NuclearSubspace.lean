import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.D01_10

namespace JointAnalysis.AN07.NuclearSubspace.Spec

/-- AN07-D01-17, subspace assertion with the induced topology. -/
def Subspace : Prop :=
  ∀ {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [Module ℝ E] [IsScalarTower ℝ 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul 𝕜 E] [LocallyConvexSpace ℝ E] [T2Space E],
    D01_10.Spec.NuclearSpaceValue 𝕜 E → ∀ M : Submodule 𝕜 E,
    letI : LocallyConvexSpace ℝ M :=
      LocallyConvexSpace.induced (M.subtype.restrictScalars ℝ)
    D01_10.Spec.NuclearSpaceValue 𝕜 M

end JointAnalysis.AN07.NuclearSubspace.Spec
