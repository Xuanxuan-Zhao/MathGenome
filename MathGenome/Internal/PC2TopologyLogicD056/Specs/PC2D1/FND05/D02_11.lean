import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.ClusterPaths
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.ClusterInterval

namespace PC2D1.FND05.D02_11
open Weihrauch ClusterPaths CompactExamples RationalCodes
attribute [local instance] PiNat.metricSpace

def clusterPointsSpec : Prop :=
  Equivalent (clusterChoice point) jumpedPath ∧
  Equivalent (clusterChoice unitCenter) jumpedPath

end PC2D1.FND05.D02_11
