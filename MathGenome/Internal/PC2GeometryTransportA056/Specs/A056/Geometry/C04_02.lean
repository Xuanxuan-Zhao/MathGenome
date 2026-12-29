import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GPolyData
import Mathlib.Analysis.Convex.Body

open Filter Topology
universe u
namespace A056.Geometry

def C04_02Spec.statement : Prop :=
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V],
    (∀ (c : V) (r : ℝ), IsCompact {K : ConvexBody V | (K : Set V) ⊆ Metric.closedBall c r}) ∧
    (∀ K : ConvexBody V, ∃ P : ℕ → ConvexBody V,
      (∀ i, IsPolytope (P i : Set V) ∧ P i ≤ K) ∧ Tendsto P atTop (𝓝 K)) ∧
    (∀ K : ConvexBody V, ∃ Q : ℕ → ConvexBody V,
      (∀ i, IsPolytope (Q i : Set V) ∧ (interior (Q i : Set V)).Nonempty) ∧
      Tendsto Q atTop (𝓝 K))

end A056.Geometry
