import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.C8_1

/-! TOP02-8.1. Transparent exports of the shared Whitney definitions. -/
namespace JointTopology.Surgery.C8_1
open JointTopology.Whitney.Contracts
noncomputable section

abbrev Stratum : StratumType := @JointTopology.Whitney.Stratum

abbrev relativeClosure : relativeClosureType := @JointTopology.Whitney.relativeClosure

abbrev Incident : IncidentType := @JointTopology.Whitney.Incident

abbrev Stratification : StratificationType := @JointTopology.Whitney.Stratification

abbrev PlaneLimit : PlaneLimitType := @JointTopology.Whitney.PlaneLimit

abbrev coords : coordsType := @JointTopology.Whitney.coords

abbrev tangentPlane : tangentPlaneType := @JointTopology.Whitney.tangentPlane

abbrev secant : secantType := @JointTopology.Whitney.secant

abbrev TangentLimit : TangentLimitType := @JointTopology.Whitney.TangentLimit

abbrev ConditionA : ConditionAType := @JointTopology.Whitney.ConditionA

abbrev ConditionB : ConditionBType := @JointTopology.Whitney.ConditionB

abbrev IsWhitney : IsWhitneyType := @JointTopology.Whitney.IsWhitney

end
end JointTopology.Surgery.C8_1
