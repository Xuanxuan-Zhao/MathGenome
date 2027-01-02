import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.HandleBatchData
noncomputable section
namespace IndexGeometry.TOP08.HandleBlockGeometry.Stages.Place
open JointTopology HandleData
def singleSpec : Prop :=
  ∀ {d k q : ℕ} {M N : Closed.{0} d} {C : Cobordism M N}
    {a : SurgeryData.Framing M k q} (S : SurgeryData.Trace a C),
    BatchModel (HandleOrder.Batch.single S)
end IndexGeometry.TOP08.HandleBlockGeometry.Stages.Place
