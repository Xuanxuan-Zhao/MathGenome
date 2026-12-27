import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.StrongDual
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.BarrelUB

namespace JointAnalysis.AN07.BidualEmbeddingSpec

/-- The topology assertion in AN07-D01-05 uses only barrelledness. -/
def Embedding : Prop :=
  ∀ (𝕜 E : Type*) [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [Module ℝ E] [IsScalarTower ℝ 𝕜 E] [TopologicalSpace E] [T2Space E]
    (h : ExpandedFA.P1.LCS 𝕜 E), IsBarrelled 𝕜 E →
    letI : ContinuousSMul 𝕜 E := h.1.2
    Topology.IsEmbedding (StrongDualSpec.jValue 𝕜 E)

end JointAnalysis.AN07.BidualEmbeddingSpec
