import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.TOP01.DimTest
import Mathlib.Topology.Bases
import Mathlib.Topology.Clopen

namespace PC2D1.TOP01.G2_5.Expected
open TopologicalSpace DimValue
universe u

def dimLE_zero_iff_clopen_basis : Prop :=
  ∀ (X : Type u) [TopologicalSpace X] [MetrizableSpace X] [CompactSpace X],
    DimLE X 0 ↔ IsTopologicalBasis {s : Set X | IsClopen s}

end PC2D1.TOP01.G2_5.Expected
