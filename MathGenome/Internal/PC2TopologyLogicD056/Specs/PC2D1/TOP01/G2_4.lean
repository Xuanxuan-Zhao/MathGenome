import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.TOP01.DimValue
import Mathlib.Order.Bounds.Defs

namespace PC2D1.TOP01.G2_4.Expected
open TopologicalSpace DimValue
universe u v

def dim_finite_closed_union : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] [MetrizableSpace X] [CompactSpace X]
    {ι : Type v} [Finite ι] [Nonempty ι] (F : ι → Set X) (hF : ∀ i, IsClosed (F i)),
    (⋃ i, F i) = Set.univ →
    IsGreatest (Set.range fun i =>
      letI : CompactSpace (F i) := isCompact_iff_compactSpace.mp (hF i).isCompact
      Dim (F i)) (Dim X)

end PC2D1.TOP01.G2_4.Expected
