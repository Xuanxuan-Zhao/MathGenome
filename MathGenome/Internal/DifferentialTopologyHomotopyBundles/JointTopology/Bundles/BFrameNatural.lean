import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BFrameNatural
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BFramePull
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BFrameTwisted
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BFrameGeometry

namespace JointTopology.Bundles.FrameNatural
universe u

theorem fiber : fiberType.{u} := fiberBase
theorem degreeTwo : degreeTwoType.{u} := degreeTwoBase
theorem natural : naturalType.{u} :=
  natural_from_two Twisted.existence PullGeometry.pullback

end JointTopology.Bundles.FrameNatural
