import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.TOP01.DimTest

namespace PC2D1.TOP01.AlongClosed.Expected
open TopologicalSpace Covers DimValue
universe u v

def refineAlongClosed : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] [MetrizableSpace X] [CompactSpace X]
    (E : Set X) (hE : IsClosed E) (n : ℕ),
    (letI : CompactSpace E := isCompact_iff_compactSpace.mp hE.isCompact
     Dim E ≤ ((n : ℤ) : WithTop ℤ)) →
    ∀ {ι : Type v} [Finite ι] (A : ι → Set X), OpenCover A →
      ∃ (k : ℕ) (V : Fin k → Set X), OpenCover V ∧ Refines V A ∧
        OrderLE (fun j => (Subtype.val : E → X) ⁻¹' V j) (n + 1)

end PC2D1.TOP01.AlongClosed.Expected
