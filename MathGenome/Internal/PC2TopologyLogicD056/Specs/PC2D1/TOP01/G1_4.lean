import Mathlib.Topology.Separation.Hausdorff

namespace Specs.PC2D1.TOP01

universe u v

def compactProduct : Prop :=
  ∀ {ι : Type u} (X : ι → Type v) [∀ i, TopologicalSpace (X i)]
    [∀ i, CompactSpace (X i)], CompactSpace (∀ i, X i)

def compactProductSet : Prop :=
  ∀ {ι : Type u} {X : ι → Type v} [∀ i, TopologicalSpace (X i)]
    {K : ∀ i, Set (X i)}, (∀ i, IsCompact (K i)) → IsCompact (Set.pi Set.univ K)

def compactRange : Prop :=
  ∀ {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace X] {f : X → Y}, Continuous f → IsCompact (Set.range f)

def compactImage : Prop :=
  ∀ {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    {K : Set X} {f : X → Y}, IsCompact K → Continuous f → IsCompact (f '' K)

def closedOfCompact : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] [T2Space X] {K : Set X}, IsCompact K → IsClosed K

end Specs.PC2D1.TOP01
