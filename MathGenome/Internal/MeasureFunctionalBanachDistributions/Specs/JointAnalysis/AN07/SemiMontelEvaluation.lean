import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.StrongDual
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.D01_01

namespace JointAnalysis.AN07.SemiMontelEvaluationSpec

/-- AN07-D01-05, semireflexivity of Hausdorff semi-Montel spaces. -/
def Surjectivity : Prop :=
  ∀ (𝕜 E : Type*) [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [Module ℝ E]
    [IsScalarTower ℝ 𝕜 E] [TopologicalSpace E] [T2Space E]
    (hE : ExpandedFA.P1.LCS 𝕜 E), IsSemiMontel E →
    letI : ContinuousSMul 𝕜 E := hE.1.2
    StrongDualSpec.semiValue 𝕜 E

end JointAnalysis.AN07.SemiMontelEvaluationSpec
