import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.D01_01

open ExpandedFA.P1 Set
open scoped Topology

namespace JointAnalysis.AN07.BarrelUBSpec

/-- AN07-D01-02, forward uniform boundedness assertion, with
equicontinuity at zero written as in AN07-C05-02. -/
def UniformBoundedness : Prop :=
  ∀ (𝕜 E F ι : Type*) [RCLike 𝕜] [AddCommGroup E] [AddCommGroup F]
    [Module 𝕜 E] [Module 𝕜 F] [Module ℝ E] [Module ℝ F]
    [IsScalarTower ℝ 𝕜 E] [IsScalarTower ℝ 𝕜 F]
    [TopologicalSpace E] [TopologicalSpace F] [T2Space E] [T2Space F],
    LCS 𝕜 E → LCS 𝕜 F → IsBarrelled 𝕜 E →
    ∀ T : ι → E →L[𝕜] F, (∀ x, Bounded (range fun i => T i x)) →
      ∀ V ∈ 𝓝 (0 : F), ∃ U ∈ 𝓝 (0 : E), ∀ i, T i '' U ⊆ V

end JointAnalysis.AN07.BarrelUBSpec
