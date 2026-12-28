import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.C8_9

namespace JointTopology.Surgery.C8_9
open JointTopology.ControlContracts
noncomputable section
universe u v w z t

abbrev StratumTube : StratumTubeType.{u,w,z} := @JointTopology.Control.StratumTube.{u,w,z}

abbrev Lower : LowerType.{u,v} := @JointTopology.Control.Lower.{u,v}

abbrev System : SystemType.{u,v,w,z} := @JointTopology.Control.System.{u,v,w,z}

abbrev inclusion : inclusionType.{u,v} := @JointTopology.Control.inclusion.{u,v}

abbrev BaseMap : BaseMapType.{u,v,t} := @JointTopology.Control.BaseMap.{u,v,t}

abbrev PairDerivative : PairDerivativeType.{u,w,z} := @JointTopology.Control.PairDerivative.{u,w,z}

abbrev Compatible : CompatibleType.{u,v,w,z,t} := @JointTopology.Control.Compatible.{u,v,w,z,t}

abbrev CompatibleTubeData : CompatibleTubeDataType.{u,v,w,z,t} := @JointTopology.Control.CompatibleTubeData.{u,v,w,z,t}

abbrev SmoothField : SmoothFieldType.{u} := @JointTopology.Control.SmoothField.{u}

abbrev Fields : FieldsType.{u,v} := @JointTopology.Control.Fields.{u,v}

abbrev Controlled : ControlledType.{u,v,w,z} := @JointTopology.Control.Controlled.{u,v,w,z}

end
end JointTopology.Surgery.C8_9
