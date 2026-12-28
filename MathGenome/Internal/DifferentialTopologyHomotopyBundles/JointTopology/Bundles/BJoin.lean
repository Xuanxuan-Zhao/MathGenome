import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BJoin

noncomputable section
namespace JointTopology.Bundles.API

abbrev EG : Expected.EGType := @JointTopology.Bundles.EG
def joinTopology : Expected.joinTopologyType := @JointTopology.Bundles.EG.topology
def joinAction : Expected.joinActionType := @JointTopology.Bundles.EG.action
def joinOrbit : Expected.joinOrbitType := @JointTopology.Bundles.EG.orbit
abbrev BG : Expected.BGType := @JointTopology.Bundles.BG
def joinProjection : Expected.joinProjectionType := @JointTopology.Bundles.EG.proj
def mapEG : Expected.mapEGType := @JointTopology.Bundles.EG.map
def mapBG : Expected.mapBGType := @JointTopology.Bundles.BG.map

end JointTopology.Bundles.API
