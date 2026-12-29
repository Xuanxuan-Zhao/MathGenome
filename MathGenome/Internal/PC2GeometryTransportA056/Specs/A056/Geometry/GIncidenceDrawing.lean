import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GLines
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GSeparateStrands

namespace A056.GIncidenceDrawingSpec

def incidenceDrawing : Prop :=
  ∀ (P : Finset (E 2)) (L : Finset PlanarLine),
    ∃ G : SimpleGraph ↥P,
      (∀ a b : ↥P, G.Adj a b ↔ a ≠ b ∧
        (∃ l ∈ L, a.val ∈ l.val ∧ b.val ∈ l.val) ∧
        ∀ v : ↥P, v.val ∉ openSegment ℝ a.val b.val) ∧
      incidenceCount P L ≤ G.edgeSet.ncard + L.card ∧
      ∃ D : PlaneDrawing G, (∀ a, D.point a = planeCoordinates a.val) ∧
        D.Good ∧ D.crossings.Finite ∧ D.crossingCount ≤ L.card.choose 2

end A056.GIncidenceDrawingSpec
