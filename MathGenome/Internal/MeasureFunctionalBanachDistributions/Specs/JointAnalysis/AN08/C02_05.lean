import MathGenome.Internal.FunctionalAnalysis.Specs.ExpandedFA.P1.C12DualPair
import MathGenome.Internal.FunctionalAnalysis.Specs.ExpandedFA.P1.UcStability

/-! AN08-C02-05. Arbitrary filters include nets with their specified weak limit. -/
namespace JointAnalysis.AN08.C02_05.Spec

open ExpandedFA.P1 Filter
open scoped Topology
universe u v w

def normRecovery : Prop :=
  ∀ (𝕜 : Type u) (E : Type v) [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E],
    C14UniformConvexity.Spec.UniformlyConvexValue 𝕜 E →
    ∀ (ι : Type w) (l : Filter ι) (s : ι → E) (x : E),
    Tendsto s l (@nhds E (C12DualPairSpec.DualPairTopologyValue 𝕜 E
      (E →L[𝕜] 𝕜) (topDualPairing 𝕜 E)) x) →
    Tendsto (fun i => ‖s i‖) l (𝓝 ‖x‖) →
    Tendsto (fun i => ‖s i - x‖) l (𝓝 0)

def subspace : Prop := UcStability.Spec.Subspace.{u,v}
def quotient : Prop := UcStability.Spec.Quotient.{u,v}

end JointAnalysis.AN08.C02_05.Spec
