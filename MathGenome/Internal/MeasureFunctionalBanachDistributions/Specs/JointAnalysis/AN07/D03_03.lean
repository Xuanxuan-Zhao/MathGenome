import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.BilinearBound
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.TensorTopology

open ExpandedFA.P1
open scoped TensorProduct
namespace JointAnalysis.AN07.D03_03Spec
open TensorTopologySpec D03_01Spec

def Universal : Prop :=
  ∀ {𝕜 E F G : Type*} [RCLike 𝕜] [AddCommGroup E] [AddCommGroup F] [AddCommGroup G]
    [Module 𝕜 E] [Module 𝕜 F] [Module 𝕜 G]
    [Module ℝ E] [Module ℝ F] [Module ℝ G]
    [IsScalarTower ℝ 𝕜 E] [IsScalarTower ℝ 𝕜 F] [IsScalarTower ℝ 𝕜 G]
    [TopologicalSpace E] [TopologicalSpace F] [TopologicalSpace G]
    [T2Space E] [T2Space F] [T2Space G],
    LCS 𝕜 E → LCS 𝕜 F → LCS 𝕜 G → ∀ b : E →ₗ[𝕜] F →ₗ[𝕜] G,
    Continuous (fun z : E × F => b z.1 z.2) ↔
      Continuous (fun u : Space true 𝕜 E F => TensorProduct.lift b u)

def NormFormula : Prop :=
  ∀ (𝕜 E F : Type*) [RCLike 𝕜] [NormedAddCommGroup E] [NormedAddCommGroup F]
    [NormedSpace 𝕜 E] [NormedSpace 𝕜 F] (u : E ⊗[𝕜] F),
    projectiveValue (normSeminorm 𝕜 E) (normSeminorm 𝕜 F) u =
      sSup {a : ℝ | ∃ b : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜,
        (∀ x y, ‖b x y‖ ≤ ‖x‖ * ‖y‖) ∧ ‖TensorProduct.lift b u‖ = a}

end JointAnalysis.AN07.D03_03Spec
