import Mathlib.Topology.MetricSpace.ProperSpace
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.MaximalNets
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.NetGraph

namespace Specs.Geo05

universe u

/-- In a proper metric space, the graph on a positive-radius separated set
has finite neighbor sets at every vertex. -/
def netGraph_finite_neighborSet : Prop :=
  ∀ {X : Type u} [MetricSpace X] [ProperSpace X] {r : ℝ} {V : Set X},
    0 < r → IsSeparated r V → ∀ v : V,
      ((_root_.Geo05.NetGraphSpec.graph r V).neighborSet v).Finite

end Specs.Geo05
