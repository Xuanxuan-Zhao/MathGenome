import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.TVS
import Mathlib.Topology.Algebra.LinearMapCompletion

/-! AN07-D03-08. IsUniformAddGroup fixes the translation uniformity.
Local convexity is treated separately over the underlying real space.
The other assertions hold for arbitrary Hausdorff TVS. -/
open UniformSpace Topology Set
namespace JointAnalysis.AN07.LCSCompletionSpec

def Construction : Prop :=
  ∀ (𝕜 E : Type*) [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [UniformSpace E] [IsUniformAddGroup E] [T2Space E] [ContinuousSMul 𝕜 E],
    letI := uniformContinuousConstSMul_of_continuousConstSMul 𝕜 E
    T2Space (Completion E) ∧ CompleteSpace (Completion E) ∧
    IsUniformAddGroup (Completion E) ∧ ContinuousSMul 𝕜 (Completion E) ∧
    IsEmbedding (Completion.toComplL : E →L[𝕜] Completion E) ∧
    DenseRange (Completion.toComplL : E →L[𝕜] Completion E)

def Convexity : Prop :=
  ∀ (𝕜 E : Type*) [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [Module ℝ E]
    [IsScalarTower ℝ 𝕜 E] [UniformSpace E] [IsUniformAddGroup E] [T2Space E]
    [ContinuousSMul 𝕜 E] [LocallyConvexSpace ℝ E],
    letI := uniformContinuousConstSMul_of_continuousConstSMul 𝕜 E
    ∃ _ : UniformContinuousConstSMul ℝ E,
      IsScalarTower ℝ 𝕜 (Completion E) ∧ LocallyConvexSpace ℝ (Completion E)

def Extension : Prop :=
  ∀ (𝕜 E F : Type*) [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [UniformSpace E] [IsUniformAddGroup E] [T2Space E] [ContinuousSMul 𝕜 E]
    [AddCommGroup F] [Module 𝕜 F] [UniformSpace F] [IsUniformAddGroup F]
    [T2Space F] [ContinuousSMul 𝕜 F] [CompleteSpace F] (f : E →L[𝕜] F),
    letI := uniformContinuousConstSMul_of_continuousConstSMul 𝕜 E
    ∃! g : Completion E →L[𝕜] F, ∀ x : E, g x = f x

def Embedding : Prop :=
  ∀ (𝕜 E F : Type*) [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [UniformSpace E] [IsUniformAddGroup E] [T2Space E] [ContinuousSMul 𝕜 E]
    [AddCommGroup F] [Module 𝕜 F] [UniformSpace F] [IsUniformAddGroup F]
    [T2Space F] [ContinuousSMul 𝕜 F] (f : E →L[𝕜] F), IsEmbedding f →
    letI := uniformContinuousConstSMul_of_continuousConstSMul 𝕜 E
    letI := uniformContinuousConstSMul_of_continuousConstSMul 𝕜 F
    (∀ x : E, f.completion x = (f x : Completion F)) ∧
    IsEmbedding f.completion ∧
    range f.completion = closure (range fun x : E => (f x : Completion F))

end JointAnalysis.AN07.LCSCompletionSpec
