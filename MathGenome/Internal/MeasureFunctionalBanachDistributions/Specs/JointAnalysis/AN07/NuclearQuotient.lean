import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.D01_10
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Quotient

namespace JointAnalysis.AN07.NuclearQuotient.Spec

/-- AN07-D01-17, quotient assertion with the quotient topology. -/
def QuotientNuclear : Prop :=
  ∀ {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [Module ℝ E] [IsScalarTower ℝ 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul 𝕜 E] [LocallyConvexSpace ℝ E] [T2Space E],
    D01_10.Spec.NuclearSpaceValue 𝕜 E →
    ∀ M : Submodule 𝕜 E, IsClosed (M : Set E) →
      ∃ (t : T2Space (E ⧸ M)) (l : LocallyConvexSpace ℝ (E ⧸ M)),
        letI := t
        letI := l
        D01_10.Spec.NuclearSpaceValue 𝕜 (E ⧸ M)

end JointAnalysis.AN07.NuclearQuotient.Spec
