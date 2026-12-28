import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.STubeProblem

namespace JointTopology.STubeProblem
noncomputable section
universe u v w z t k

def LocalMap : TubeContracts.LocalMapType.{v,w} := @TubeData.LocalMap.{v,w}

def FactorsThrough : TubeContracts.FactorsThroughType.{v,w,z} :=
  @TubeData.FactorsThrough.{v,w,z}

def SubmersiveAlong : TubeContracts.SubmersiveAlongType.{u,v,z} :=
  @TubeData.SubmersiveAlong.{u,v,z}

def TubeProblem : TubeContracts.TubeProblemType.{u,v,w,t,k} :=
  @TubeData.TubeProblem.{u,v,w,z,t,k}

end
end JointTopology.STubeProblem
