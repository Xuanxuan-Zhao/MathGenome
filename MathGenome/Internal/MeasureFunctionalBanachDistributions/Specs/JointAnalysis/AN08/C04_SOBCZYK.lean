import MathGenome.Internal.FunctionalAnalysis.Specs.ExpandedFA.P1.C01SequenceSpaces
import Mathlib.Analysis.Normed.Operator.Basic

open ExpandedFA.P1.C01SequenceSpaces
namespace JointAnalysis.AN08.Sobczyk.Spec

universe u v

def Extension : Prop :=
  ∀ (𝕜 : Type u) (X : Type v) [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] [TopologicalSpace.SeparableSpace X]
    (Y : Submodule 𝕜 X), IsClosed (Y : Set X) →
    ∀ T : Y →L[𝕜] SequenceC0 𝕜, ∃ S : X →L[𝕜] SequenceC0 𝕜,
      (∀ y : Y, S (y : X) = T y) ∧ ‖S‖ ≤ 2 * ‖T‖

/-- J is corestricted to its closed range with the induced norm.
A map into Y fixing Y is a projection onto Y. -/
def Projection : Prop :=
  ∀ (𝕜 : Type u) (X : Type v) [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] [TopologicalSpace.SeparableSpace X]
    (Y : Submodule 𝕜 X), IsClosed (Y : Set X) →
    ∀ J : SequenceC0 𝕜 ≃L[𝕜] Y, ∃ P : X →L[𝕜] Y,
      (∀ y : Y, P (y : X) = y) ∧
      ‖P‖ ≤ 2 * ‖J.toContinuousLinearMap‖ * ‖J.symm.toContinuousLinearMap‖

end JointAnalysis.AN08.Sobczyk.Spec
