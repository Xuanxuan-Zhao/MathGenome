import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Common.TransverseTest

/-! Full and boundary transversality for smooth maps to an ambient manifold
with a specified smoothly embedded subset. -/
namespace JointTopology.TransverseTest

abbrev IsTransverseAt : Contracts.IsTransverseAtType :=
  @JointTopology.IsTransverseAt

abbrev IsTransverseOn : Contracts.IsTransverseOnType :=
  @JointTopology.IsTransverseOn

abbrev IsTransverse : Contracts.IsTransverseType :=
  @JointTopology.IsTransverse

abbrev IsBoundaryTransverseAt : Contracts.IsBoundaryTransverseAtType :=
  @JointTopology.IsBoundaryTransverseAt

abbrev IsBoundaryTransverseOn : Contracts.IsBoundaryTransverseOnType :=
  @JointTopology.IsBoundaryTransverseOn

abbrev IsBoundaryTransverse : Contracts.IsBoundaryTransverseType :=
  @JointTopology.IsBoundaryTransverse

end JointTopology.TransverseTest
