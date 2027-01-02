import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.TOP01.G1_4

namespace PC2D1.TOP01

universe u v

theorem compactProduct {ι : Type u} (X : ι → Type v) [∀ i, TopologicalSpace (X i)]
    [∀ i, CompactSpace (X i)] : CompactSpace (∀ i, X i) :=
  Pi.compactSpace

theorem compactProductSet {ι : Type u} {X : ι → Type v} [∀ i, TopologicalSpace (X i)]
    {K : ∀ i, Set (X i)} (hK : ∀ i, IsCompact (K i)) : IsCompact (Set.pi Set.univ K) :=
  isCompact_univ_pi hK

theorem compactRange {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace X] {f : X → Y} (hf : Continuous f) : IsCompact (Set.range f) :=
  isCompact_range hf

theorem compactImage {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    {K : Set X} {f : X → Y} (hK : IsCompact K) (hf : Continuous f) : IsCompact (f '' K) :=
  hK.image hf

theorem closedOfCompact {X : Type u} [TopologicalSpace X] [T2Space X] {K : Set X}
    (hK : IsCompact K) : IsClosed K :=
  hK.isClosed

end PC2D1.TOP01
