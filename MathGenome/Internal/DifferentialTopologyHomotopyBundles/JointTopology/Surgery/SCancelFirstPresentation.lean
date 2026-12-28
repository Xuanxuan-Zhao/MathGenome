import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SCancelFirstSeam
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SCancelFirstWall
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SCancelFirstPresentation
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SCancelFirstSeam
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SCancelFirstWall

namespace JointTopology.Cancellation.SignedChart.PlaneChart.Atlas

/-- Complete the marked presentation at the collar and width chosen in the seam comparison. -/
theorem firstPresentation_conditional.{u}
    (firstSeam : Seam.firstSeamType.{u}) (finishWall : Seam.finishWallType.{u}) :
    firstPresentationType.{u} := by
  intro d k q _ _ A L M C D a N S p c₀ hS B hfoot hdisk w G
  obtain ⟨c, e, he, R, hR⟩ := firstSeam S p c₀ hS B hfoot hdisk w G
  exact ⟨c, e, he, finishWall he R hR⟩

end JointTopology.Cancellation.SignedChart.PlaneChart.Atlas

section
universe manual_level0
theorem _root_.«JointTopology».«Cancellation».«SignedChart».«PlaneChart».«Atlas».«firstPresentation» : _root_.«JointTopology».«Cancellation».«SignedChart».«PlaneChart».«Atlas».«firstPresentationType».{manual_level0} :=
  @_root_.«JointTopology».«Cancellation».«SignedChart».«PlaneChart».«Atlas».«firstPresentation_conditional».{manual_level0} (@_root_.«JointTopology».«Cancellation».«SignedChart».«PlaneChart».«Atlas».«Seam».«firstSeam».{manual_level0}) (@_root_.«JointTopology».«Cancellation».«SignedChart».«PlaneChart».«Atlas».«Seam».«finishWall».{manual_level0})
end
