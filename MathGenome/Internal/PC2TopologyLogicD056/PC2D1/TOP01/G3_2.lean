import Mathlib.Topology.Connected.LocallyConnected

universe u v

namespace PC2D1.TOP01.G3_2

theorem locallyConnected_iff_openComponents (X : Type u) [TopologicalSpace X] :
    LocallyConnectedSpace X ↔
      ∀ U : Set X, IsOpen U → ∀ x ∈ U, IsOpen (connectedComponentIn U x) :=
  locallyConnectedSpace_iff_connectedComponentIn_open

theorem locallyConnected_quotient_image {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] [LocallyConnectedSpace X]
    {q : X → Y} (hq : Topology.IsQuotientMap q) : LocallyConnectedSpace Y :=
  hq.isCoinducing.locallyConnectedSpace

end PC2D1.TOP01.G3_2
