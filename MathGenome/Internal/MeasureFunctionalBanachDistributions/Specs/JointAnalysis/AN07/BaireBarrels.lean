import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.D01_01
import Mathlib.Topology.Baire.Lemmas

namespace JointAnalysis.AN07.BaireBarrelsSpec

/-- First assertion of AN07-D01-02, paper.tex 4815. -/
def baireBarrelled : Prop :=
  ∀ (𝕜 E : Type*) [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [Module ℝ E]
    [IsScalarTower ℝ 𝕜 E] [TopologicalSpace E] [T2Space E] [BaireSpace E],
    ExpandedFA.P1.LCS 𝕜 E → IsBarrelled 𝕜 E

end JointAnalysis.AN07.BaireBarrelsSpec
