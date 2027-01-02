import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.Effros
import Mathlib.Topology.Sets.VietorisTopology

namespace PC2D1.FND06.C02_10a.Expected
open TopologicalSpace
universe u

def closed_sets : Prop :=
  ∀ (X : Type u) [TopologicalSpace X] [PolishSpace X],
    StandardBorelSpace (Closeds X) ∧
    MeasurableSet {F : Closeds X | IsCompact (F : Set X)} ∧
    MeasurableSpace.comap (Compacts.toCloseds (α := X)) Effros.effrosSpace =
      borel (Compacts X)

end PC2D1.FND06.C02_10a.Expected
