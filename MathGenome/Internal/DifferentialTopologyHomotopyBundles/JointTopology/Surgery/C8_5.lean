import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.C8_5

/-! TOP02-8.5. Transparent exports of the shared fiber and map definitions. -/
namespace JointTopology.Surgery.C8_5
open JointTopology.Whitney.Contracts
noncomputable section

abbrev IsStratifiedMap : IsStratifiedMapType := @JointTopology.Whitney.IsStratifiedMap

abbrev IsContinuousStratumwiseSmooth : IsContinuousStratumwiseSmoothType := @JointTopology.Whitney.IsContinuousStratumwiseSmooth

abbrev fiberPlane : fiberPlaneType := @JointTopology.Whitney.fiberPlane

abbrev ConditionAf : ConditionAfType := @JointTopology.Whitney.ConditionAf

abbrev IsThomMap : IsThomMapType := @JointTopology.Whitney.IsThomMap

end
end JointTopology.Surgery.C8_5
