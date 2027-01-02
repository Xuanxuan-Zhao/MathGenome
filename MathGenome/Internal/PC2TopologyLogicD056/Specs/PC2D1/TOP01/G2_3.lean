import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.TOP01.DimValue

namespace PC2D1.TOP01.G2_3.Expected
open TopologicalSpace PC2D1.TOP01.DimValue
universe u

def dim_closedSubspace_le : Prop :=
  ∀ (X : Type u) [TopologicalSpace X] [MetrizableSpace X] [CompactSpace X]
    (Y : Set X) (hY : IsClosed Y),
    letI : CompactSpace Y := isCompact_iff_compactSpace.mp hY.isCompact
    Dim Y ≤ Dim X

end PC2D1.TOP01.G2_3.Expected
