import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.DualDisk
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.C06_01

namespace JointAnalysis.AN07.PolarSeminormSpec

open ExpandedFA.P1.Alaoglu.Spec

def diskProperties : Prop :=
  ∀ (𝕜 E : Type*) [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [Module ℝ E] [IsScalarTower ℝ 𝕜 E] [TopologicalSpace E] [T2Space E],
    ExpandedFA.P1.LCS 𝕜 E → ∀ p : Seminorm 𝕜 E, Continuous p →
    polar 𝕜 {x | p x < 1} = dualDisk p ∧
    polar 𝕜 {x | p x ≤ 1} = dualDisk p ∧
    (∀ f ∈ dualDisk p, ∀ x, p x = 0 → f x = 0) ∧
    @IsCompact _ (weakStarTopology 𝕜 E) (dualDisk p) ∧
    AbsolutelyConvex 𝕜 (dualDisk p) ∧
    0 ∈ dualDisk p ∧
    ∀ x : E, sSup ((fun f : E →L[𝕜] 𝕜 => ‖f x‖) '' dualDisk p) = p x ∧
      ∃ f ∈ dualDisk p, f x = (p x : 𝕜)

end JointAnalysis.AN07.PolarSeminormSpec
