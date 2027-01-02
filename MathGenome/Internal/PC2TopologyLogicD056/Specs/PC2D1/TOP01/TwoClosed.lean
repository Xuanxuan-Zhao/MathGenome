import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.TOP01.DimValue

namespace PC2D1.TOP01.TwoClosed.Expected
open TopologicalSpace DimValue
universe u

def dim_le_of_two_closed : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] [MetrizableSpace X] [CompactSpace X]
    (F G : Set X) (hF : IsClosed F) (hG : IsClosed G), F ∪ G = Set.univ →
    ∀ n : ℕ,
    (letI : CompactSpace F := isCompact_iff_compactSpace.mp hF.isCompact
     Dim F ≤ ((n : ℤ) : WithTop ℤ)) →
    (letI : CompactSpace G := isCompact_iff_compactSpace.mp hG.isCompact
     Dim G ≤ ((n : ℤ) : WithTop ℤ)) →
    Dim X ≤ ((n : ℤ) : WithTop ℤ)

end PC2D1.TOP01.TwoClosed.Expected
