import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.VectorTesting

open TopologicalSpace P102.U4
open Specs.JointAnalysis.AN11.Schwartz
namespace JointAnalysis.AN11.D01_01Spec

universe u
def testingType : Prop := VectorTestingSpec.testType.{u} ∧ VectorTestingSpec.schwartzType.{u}

def completeType : Prop :=
  ∀ {E : Type*} [AddCommGroup E] [Module ℂ E] [Module ℝ E] [IsScalarTower ℝ ℂ E]
    [UniformSpace E] [IsUniformAddGroup E] [ContinuousSMul ℂ E] [LocallyConvexSpace ℝ E]
    [T2Space E] [CompleteSpace E] (d : ℕ),
    (∀ U : Opens (Space d), CompleteSpace (TestSpace ℂ U →L[ℂ] E)) ∧
      CompleteSpace (SpaceValue d →L[ℂ] E)

end JointAnalysis.AN11.D01_01Spec
