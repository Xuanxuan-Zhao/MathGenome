import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DTubeModel
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DTubeAttachment
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DTubeReplacement

namespace JointTopology.BallTube
universe u

/-- Mark the outgoing boundary of the rounded attachment. The same old map
preserves the incoming face and fixes a uniform initial part of its collar. -/
theorem modelStep : modelStepType.{u} := by
  intro d hd A L M C c D z Z hZ e u φ H b K he hu hu' hs hb J hj heq hplots
    a i R r hr hr' hgap cap root
  obtain ⟨B, hin, hgerm, hold, hfree, hedge, hchart⟩ :=
    modelAttachment hd c Z hZ he hu hu' hs hb J hj heq hplots a i R r hr hr' hgap cap root
  obtain ⟨E, hkeep, hinsert⟩ :=
    markedReplacement (C := C) (D := D) (a := a) hd B hold hfree hedge hchart
  exact ⟨⟨B, E, hkeep, hinsert⟩, hin, hgerm⟩

end JointTopology.BallTube
