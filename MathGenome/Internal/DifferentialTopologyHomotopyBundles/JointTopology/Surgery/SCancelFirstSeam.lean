import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SCancelFirstSeam
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SSeamSqueeze

namespace JointTopology.Cancellation.SignedChart.PlaneChart.Atlas.Seam

/-- The original incoming germ and the prescribed outgoing marking can be retained
while joining the collar and handle and smoothing the attaching plane. -/
theorem firstSeam.{u} : firstSeamType.{u} := Repair.Squeeze.seam.{u}

end JointTopology.Cancellation.SignedChart.PlaneChart.Atlas.Seam
