import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.D03_02
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.C02_04
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.TensorKernel

namespace JointAnalysis.AN07.D03_07Spec
open TensorTopologySpec ExpandedFA.P1

def closedQuotients : Prop :=
  ∀ (𝕜 E F : Type*) [RCLike 𝕜] [AddCommGroup E] [AddCommGroup F]
    [Module 𝕜 E] [Module 𝕜 F] [Module ℝ E] [Module ℝ F]
    [IsScalarTower ℝ 𝕜 E] [IsScalarTower ℝ 𝕜 F]
    [TopologicalSpace E] [TopologicalSpace F] [T2Space E] [T2Space F],
    LCS 𝕜 E → LCS 𝕜 F → ∀ (M : Submodule 𝕜 E) (N : Submodule 𝕜 F),
    IsClosed (M : Set E) → IsClosed (N : Set F) →
    let Q : Space true 𝕜 E F →ₗ[𝕜] Space true 𝕜 (E ⧸ M) (F ⧸ N) :=
      TensorProduct.map M.mkQ N.mkQ
    LinearMap.ker (TensorProduct.map M.mkQ N.mkQ) =
        LinearMap.range (LinearMap.rTensor F M.subtype) ⊔
        LinearMap.range (LinearMap.lTensor E N.subtype) ∧
    IsClosed (LinearMap.ker Q : Set (Space true 𝕜 E F)) ∧
    ∃ e : (Space true 𝕜 E F ⧸ LinearMap.ker Q) ≃L[𝕜] Space true 𝕜 (E ⧸ M) (F ⧸ N),
      ∀ u, e ((LinearMap.ker Q).mkQ u) = Q u

end JointAnalysis.AN07.D03_07Spec
