import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GDrawing

universe u
namespace A056.GPlanarBoundSpec
open Specs.FiniteCombinatorics.Graph.Plane.Foundations

def drawingType : Prop :=
  ∀ {V : Type u} [Finite V] {G : SimpleGraph V} (D : PlaneDrawing G),
    D.Good → D.crossings = ∅ →
      ∃ P : Drawing G, P.point = D.point ∧ P.edge = D.edge

def planarBoundType : Prop :=
  ∀ {V : Type u} [Finite V] {G : SimpleGraph V} (D : PlaneDrawing G),
    D.Good → D.crossings = ∅ → Nat.card G.edgeSet ≤ 3 * Nat.card V

def crossingBoundType : Prop :=
  ∀ {V : Type u} [Finite V] {G : SimpleGraph V} (D : PlaneDrawing G),
    D.Good → Nat.card G.edgeSet - 3 * Nat.card V ≤ D.crossingCount

end A056.GPlanarBoundSpec
