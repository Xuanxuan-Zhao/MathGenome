import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SCancelFirstPresentation
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SCancelFirstPresentation
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SCancelFirstReduction

namespace JointTopology.Cancellation.SignedChart.PlaneChart.Atlas

universe u

/-- Transfer the marked presentation at a smaller rounding width to the
original first region, keeping the same plane chart and gluing. -/
theorem firstCompare_conditional (present : firstPresentationType.{u}) :
    firstCompareType.{u} := by
  intro d k q hk hq A L M C D a N S p c₀ hS B hfoot hdisk w G
  obtain ⟨c, e, he, ⟨T⟩⟩ := present S p c₀ hS B hfoot hdisk w G
  exact ⟨c, T.transfer he hS⟩

end JointTopology.Cancellation.SignedChart.PlaneChart.Atlas

section
universe manual_level0
theorem _root_.«JointTopology».«Cancellation».«SignedChart».«PlaneChart».«Atlas».«firstCompare» : _root_.«JointTopology».«Cancellation».«SignedChart».«PlaneChart».«Atlas».«firstCompareType».{manual_level0} :=
  @_root_.«JointTopology».«Cancellation».«SignedChart».«PlaneChart».«Atlas».«firstCompare_conditional».{manual_level0} (@_root_.«JointTopology».«Cancellation».«SignedChart».«PlaneChart».«Atlas».«firstPresentation».{manual_level0})
end
