import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.D03_01
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.PolarSeminorm
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Analysis.Normed.Module.Seminorm.Norm
import Mathlib.Analysis.Normed.Operator.Basic

open scoped TensorProduct
namespace JointAnalysis.AN07.TensorEvaluationSpec

/-- The subspace topology comes from pointwise convergence on E. -/
abbrev Disk {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [TopologicalSpace E] (p : Seminorm 𝕜 E) :=
  {φ : WeakDual 𝕜 E // φ.toStrongDual ∈ dualDisk p}

def representation : Prop :=
  ∀ (𝕜 E F : Type*) [RCLike 𝕜] [AddCommGroup E] [AddCommGroup F]
    [Module 𝕜 E] [Module 𝕜 F] [Module ℝ E] [Module ℝ F]
    [IsScalarTower ℝ 𝕜 E] [IsScalarTower ℝ 𝕜 F]
    [TopologicalSpace E] [TopologicalSpace F] [T2Space E] [T2Space F],
    ExpandedFA.P1.LCS 𝕜 E → ExpandedFA.P1.LCS 𝕜 F →
    ∀ (p : Seminorm 𝕜 E) (q : Seminorm 𝕜 F), Continuous p → Continuous q →
    T2Space (Disk p × Disk q) ∧
    ∃ _inst : CompactSpace (Disk p × Disk q),
      ∃ T : E ⊗[𝕜] F →ₗ[𝕜] C(Disk p × Disk q, 𝕜), ∀ u,
        (∀ z, T u z = D03_01Spec.productEvalValue
          z.1.val.toStrongDual z.2.val.toStrongDual u) ∧
        ‖T u‖ = D03_01Spec.injectiveValue p q u

def normDisk : Prop :=
  ∀ (𝕜 E : Type*) [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E],
    dualDisk (normSeminorm 𝕜 E) = Metric.closedBall (0 : E →L[𝕜] 𝕜) 1

end JointAnalysis.AN07.TensorEvaluationSpec
