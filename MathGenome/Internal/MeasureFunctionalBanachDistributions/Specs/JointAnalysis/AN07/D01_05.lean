import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.SemiMontelEvaluation

namespace JointAnalysis.AN07.D01_05Spec

/-- The compactness condition alone gives surjectivity of evaluation. -/
def Semireflexivity.{u,v} : Prop := SemiMontelEvaluationSpec.Surjectivity.{u,v}

/-- For a Montel space evaluation is a linear homeomorphism onto the strong bidual. -/
def Reflexivity : Prop :=
  ∀ (𝕜 E : Type*) [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [Module ℝ E]
    [IsScalarTower ℝ 𝕜 E] [TopologicalSpace E] [T2Space E]
    (hE : ExpandedFA.P1.LCS 𝕜 E), IsMontel 𝕜 E →
    letI : ContinuousSMul 𝕜 E := hE.1.2
    StrongDualSpec.reflexiveValue 𝕜 E

end JointAnalysis.AN07.D01_05Spec
