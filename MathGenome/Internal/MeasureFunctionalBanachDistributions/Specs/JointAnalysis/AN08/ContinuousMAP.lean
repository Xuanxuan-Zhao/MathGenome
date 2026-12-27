import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.C06_05
import Mathlib.Topology.ContinuousMap.Compact

namespace JointAnalysis.AN08.Specs

/-- The C(K) assertion of AN08-C06-07. -/
def continuousMap_MAP : Prop :=
  ∀ (𝕜 K : Type*) [RCLike 𝕜] [TopologicalSpace K] [CompactSpace K] [T2Space K],
    HasMetricApproximationProperty 𝕜 C(K, 𝕜)

end JointAnalysis.AN08.Specs
