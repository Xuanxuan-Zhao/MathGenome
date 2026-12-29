import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GDrawing

universe u
namespace A056.D03_02Spec

def crossingLemmaType : Prop :=
  ∀ {V : Type u} [Finite V] {G : SimpleGraph V} (D : PlaneDrawing G),
    D.Good → 1 ≤ Nat.card V → 4 * Nat.card V ≤ Nat.card G.edgeSet →
    (Nat.card G.edgeSet : ℝ)^3 / (64 * (Nat.card V : ℝ)^2) ≤ (D.crossingCount : ℝ)

end A056.D03_02Spec
