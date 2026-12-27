import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.D03_05
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.C06_04

namespace JointAnalysis.AN08.Summing.Spec
open ExpandedFA.P1 C12DualPairSpec Filter
open scoped Topology
universe u v

def tendsto_of_weakType : Prop :=
  ∀ {𝕜 : Type} [RCLike 𝕜] {X : Type u} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    {Y : Type v} [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    [CompleteSpace X] [CompleteSpace Y] {p : ℝ}, 1 ≤ p →
    ∀ T : X →L[𝕜] Y, AbsolutelySumming p T → ∀ (s : ℕ → X) (x : X),
      Tendsto s atTop (@nhds X (DualPairTopologyValue 𝕜 X (X →L[𝕜] 𝕜)
        (topDualPairing 𝕜 X)) x) →
      Tendsto (fun n => T (s n)) atTop (𝓝 (T x))

end JointAnalysis.AN08.Summing.Spec
