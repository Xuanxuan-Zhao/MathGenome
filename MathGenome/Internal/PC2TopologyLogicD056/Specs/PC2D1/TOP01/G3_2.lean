import Mathlib.Topology.Connected.LocallyConnected

universe u v

namespace Specs.PC2D1.TOP01.G3_2

def OpenComponentsCriterion : Prop :=
  ∀ (X : Type u) [TopologicalSpace X], LocallyConnectedSpace X ↔
    ∀ U : Set X, IsOpen U → ∀ x ∈ U, IsOpen (connectedComponentIn U x)

def QuotientImage : Prop :=
  ∀ {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    [LocallyConnectedSpace X] {q : X → Y}, Topology.IsQuotientMap q → LocallyConnectedSpace Y

end Specs.PC2D1.TOP01.G3_2
