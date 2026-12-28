import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.STraceLocal

namespace JointTopology.Surgery.TraceCharts.Prepared
open HandleData SurgeryData
universe u

def atlasType : Prop :=
  ∀ {d k q : ℕ} {L : Closed.{u} d} {a : Framing L k q}
    {P : Joined (topFoot a)} (D : Prepared P), Nonempty (Atlas D)

end JointTopology.Surgery.TraceCharts.Prepared
