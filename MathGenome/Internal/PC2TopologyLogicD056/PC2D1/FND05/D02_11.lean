import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.D02_11
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.ClusterPaths
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.ClusterInterval

namespace PC2D1.FND05.D02_11
open Weihrauch ClusterPaths CompactExamples RationalCodes
attribute [local instance] PiNat.metricSpace

theorem clusterPoints : clusterPointsSpec := by
  have cantor : Equivalent (clusterChoice point) jumpedPath := ClusterPaths.equivalence
  -- Both upstream sequence representations use the same paired metric names.
  have interval : Equivalent (clusterChoice unitCenter) (clusterChoice point) :=
    ClusterInterval.equivalenceTheorem
  exact ⟨cantor, Weihrauch.trans interval.1 cantor.1, Weihrauch.trans cantor.2 interval.2⟩

end PC2D1.FND05.D02_11
