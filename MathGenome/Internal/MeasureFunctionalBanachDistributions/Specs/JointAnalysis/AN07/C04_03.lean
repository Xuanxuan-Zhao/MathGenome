import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.WeakModels
import MathGenome.Internal.FunctionalAnalysis.Specs.ExpandedFA.P1.C12InitialProperties

namespace JointAnalysis.AN07.C04_03.Spec

open ExpandedFA.P1.C12DualPairSpec Filter
open scoped Topology
universe u v w z

/-- The finite balls use the seminorms x ↦ ‖B y x‖. Filters allow arbitrary nets
and the convergence criterion keeps the specified limit. -/
def Side (𝕜 : Type u) (E : Type v) (F : Type w) [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [AddCommGroup F] [Module 𝕜 F]
    (B : F →ₗ[𝕜] E →ₗ[𝕜] 𝕜) : Prop :=
  letI := Module.restrictScalars ℝ 𝕜 E
  letI := DualPairTopologyValue 𝕜 E F B
  T2Space E ∧ LocallyConvexSpace ℝ E ∧ ContinuousAdd E ∧ ContinuousSMul 𝕜 E ∧
  (∀ x : E, (𝓝 x).HasBasis (fun p : Finset F × ℝ => 0 < p.2)
    (fun p => {a : E | ∀ y ∈ p.1, ‖B y (a - x)‖ < p.2})) ∧
  (∀ g : E →ₗ[𝕜] 𝕜, Continuous g ↔ ∃! y : F, B y = g) ∧
  (∀ (ι : Type z) (l : Filter ι) (a : ι → E) (x : E),
    Tendsto a l (𝓝 x) ↔ ∀ y : F, Tendsto (fun i => B y (a i)) l (𝓝 (B y x)))

def weakDualPair : Prop :=
  ∀ (𝕜 : Type u) (E : Type v) (F : Type w) [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [AddCommGroup F] [Module 𝕜 F]
    (B : F →ₗ[𝕜] E →ₗ[𝕜] 𝕜), B.SeparatingLeft → B.SeparatingRight →
    Side.{u,v,w,z} 𝕜 E F B ∧ Side.{u,w,v,z} 𝕜 F E B.flip

end JointAnalysis.AN07.C04_03.Spec
