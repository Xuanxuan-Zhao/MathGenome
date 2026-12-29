import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GDelaunayData

namespace A056.Geometry.GDualEdgesSpec
open Delaunay

def dualEdges : Prop :=
  ∀ {P : Set (E 2)}, Admissible P → ∀ p ∈ P, ∀ q ∈ P, p ≠ q →
    (segment ℝ p q ∈ subdivision P ↔ DualEdge P p q)

end A056.Geometry.GDualEdgesSpec
