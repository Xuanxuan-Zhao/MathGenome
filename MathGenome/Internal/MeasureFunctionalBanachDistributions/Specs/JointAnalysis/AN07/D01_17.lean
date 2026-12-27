import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.NuclearSubspace
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.NuclearQuotient

namespace JointAnalysis.AN07.D01_17.Spec

/-- AN07-D01-17. Only the quotient assertion requires closedness. -/
def Permanence : Prop :=
  ∀ {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [Module ℝ E] [IsScalarTower ℝ 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul 𝕜 E] [LocallyConvexSpace ℝ E] [T2Space E],
    D01_10.Spec.NuclearSpaceValue 𝕜 E → ∀ M : Submodule 𝕜 E,
      (letI : LocallyConvexSpace ℝ M :=
         LocallyConvexSpace.induced (M.subtype.restrictScalars ℝ)
       D01_10.Spec.NuclearSpaceValue 𝕜 M) ∧
      (IsClosed (M : Set E) →
        ∃ (t : T2Space (E ⧸ M)) (l : LocallyConvexSpace ℝ (E ⧸ M)),
          letI := t
          letI := l
          D01_10.Spec.NuclearSpaceValue 𝕜 (E ⧸ M))

end JointAnalysis.AN07.D01_17.Spec
