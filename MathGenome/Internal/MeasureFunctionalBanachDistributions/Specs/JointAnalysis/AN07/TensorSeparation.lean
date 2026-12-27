import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.C04_01
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.D03_01

open scoped TensorProduct
open ExpandedFA.P1
namespace JointAnalysis.AN07.TensorSeparationSpec

def Separates : Prop :=
  ∀ (𝕜 E F : Type*) [RCLike 𝕜] [AddCommGroup E] [AddCommGroup F]
    [Module 𝕜 E] [Module 𝕜 F] [Module ℝ E] [Module ℝ F]
    [IsScalarTower ℝ 𝕜 E] [IsScalarTower ℝ 𝕜 F]
    [TopologicalSpace E] [TopologicalSpace F] [T2Space E] [T2Space F],
    LCS 𝕜 E → LCS 𝕜 F → ∀ u : E ⊗[𝕜] F, u ≠ 0 →
      ∃ (φ : E →L[𝕜] 𝕜) (ψ : F →L[𝕜] 𝕜), D03_01Spec.productEvalValue φ ψ u ≠ 0

def NormedSeparates : Prop :=
  ∀ (𝕜 E F : Type*) [RCLike 𝕜] [NormedAddCommGroup E] [NormedAddCommGroup F]
    [NormedSpace 𝕜 E] [NormedSpace 𝕜 F], ∀ u : E ⊗[𝕜] F, u ≠ 0 →
      ∃ (φ : E →L[𝕜] 𝕜) (ψ : F →L[𝕜] 𝕜),
        ‖φ‖ ≤ 1 ∧ ‖ψ‖ ≤ 1 ∧ D03_01Spec.productEvalValue φ ψ u ≠ 0

end JointAnalysis.AN07.TensorSeparationSpec
