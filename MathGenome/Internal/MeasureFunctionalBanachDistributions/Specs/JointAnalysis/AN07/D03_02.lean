import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.TensorTopology
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.TensorSeparation

namespace JointAnalysis.AN07.D03_02Spec
open TensorTopologySpec ExpandedFA.P1

universe u v w
def estimates : Prop :=
  TensorEstimatesSpec.projectiveSeminorm.{u,v,w} ∧ TensorEstimatesSpec.injectiveSeminorm.{u,v,w} ∧
  TensorEstimatesSpec.injective_le_projective.{u,v,w} ∧ TensorEstimatesSpec.cross.{u,v,w}

def hausdorff : Prop :=
  ∀ (b : Bool) (𝕜 E F : Type*) [RCLike 𝕜] [AddCommGroup E] [AddCommGroup F]
    [Module 𝕜 E] [Module 𝕜 F] [Module ℝ E] [Module ℝ F]
    [IsScalarTower ℝ 𝕜 E] [IsScalarTower ℝ 𝕜 F]
    [TopologicalSpace E] [TopologicalSpace F] [T2Space E] [T2Space F],
    LCS 𝕜 E → LCS 𝕜 F → T2Space (Space b 𝕜 E F)

def norms : Prop :=
  ∀ (b : Bool) (𝕜 E F : Type*) [RCLike 𝕜] [NormedAddCommGroup E] [NormedAddCommGroup F]
    [NormedSpace 𝕜 E] [NormedSpace 𝕜 F],
    letI : Norm (Space b 𝕜 E F) :=
      ⟨value b 𝕜 E F (normSeminorm 𝕜 E) (normSeminorm 𝕜 F)⟩
    ∃ c : NormedSpace.Core 𝕜 (Space b 𝕜 E F),
      topology b 𝕜 E F =
        (PseudoEMetricSpace.ofSeminormedSpaceCore c.toCore).toUniformSpace.toTopologicalSpace

end JointAnalysis.AN07.D03_02Spec
