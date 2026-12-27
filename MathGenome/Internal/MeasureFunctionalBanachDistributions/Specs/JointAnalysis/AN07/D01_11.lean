import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.D01_10
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.TensorTopology
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.LCSCompletion

namespace JointAnalysis.AN07.D01_11.Spec
open TensorTopologySpec UniformSpace

/-- Use the translation uniformities of the given topologies. -/
def Extends {𝕜 X Y : Type*} [RCLike 𝕜] [AddCommGroup X] [AddCommGroup Y]
    [Module 𝕜 X] [Module 𝕜 Y] [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃L[𝕜] Y) : Prop :=
  ∃ (_ : IsTopologicalAddGroup X) (_ : IsTopologicalAddGroup Y)
    (_ : ContinuousSMul 𝕜 X) (_ : ContinuousSMul 𝕜 Y),
    letI := IsTopologicalAddGroup.rightUniformSpace X
    letI := IsTopologicalAddGroup.rightUniformSpace Y
    letI : IsUniformAddGroup X := isUniformAddGroup_of_addCommGroup
    letI : IsUniformAddGroup Y := isUniformAddGroup_of_addCommGroup
    letI := uniformContinuousConstSMul_of_continuousConstSMul 𝕜 X
    letI := uniformContinuousConstSMul_of_continuousConstSMul 𝕜 Y
    ∃ g : Completion X ≃L[𝕜] Completion Y, ∀ x : X, g x = (e x : Completion Y)

/-- AN07-D01-11. Both tagged copies have the same underlying algebraic tensor. -/
def Identification : Prop :=
  ∀ (𝕜 E F : Type*) [RCLike 𝕜] [AddCommGroup E] [AddCommGroup F]
    [Module 𝕜 E] [Module 𝕜 F] [Module ℝ E] [Module ℝ F]
    [IsScalarTower ℝ 𝕜 E] [IsScalarTower ℝ 𝕜 F]
    [TopologicalSpace E] [TopologicalSpace F] [IsTopologicalAddGroup E]
    [IsTopologicalAddGroup F] [ContinuousSMul 𝕜 E] [ContinuousSMul 𝕜 F]
    [LocallyConvexSpace ℝ E] [LocallyConvexSpace ℝ F] [T2Space E] [T2Space F],
    D01_10.Spec.NuclearSpaceValue 𝕜 E →
    ∃ e : Space true 𝕜 E F ≃L[𝕜] Space false 𝕜 E F,
      (∀ u : Space true 𝕜 E F, e u = (show Space false 𝕜 E F from u)) ∧ Extends e

end JointAnalysis.AN07.D01_11.Spec
