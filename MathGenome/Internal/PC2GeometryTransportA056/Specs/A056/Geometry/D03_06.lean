import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GLines
namespace A056.Arrangement

def Simple (L : Finset PlanarLine) : Prop :=
  (∀ a ∈ L, ∀ b ∈ L, a ≠ b → a.val.direction ≠ b.val.direction) ∧
  ∀ a ∈ L, ∀ b ∈ L, ∀ c ∈ L, a ≠ b → a ≠ c → b ≠ c →
    ∀ x ∈ a.val, x ∈ b.val → x ∉ c.val

def countsSpec : Prop :=
  ∀ (L : Finset PlanarLine), 1 ≤ L.card → Simple L →
    (arrangementVertices L).ncard = L.card.choose 2 ∧
    (arrangementEdges L).ncard = L.card ^ 2 ∧
    (arrangementRegions L).ncard = 1 + L.card + L.card.choose 2
end A056.Arrangement
