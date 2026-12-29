import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.C04_02
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GBlaschke
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GPolyApprox

open Filter Topology
universe u
namespace A056.Geometry

/-- GEO-04, Result 4.2. The approximants with ambient interior may extend outside K. -/
theorem blaschke_selection_and_polytopal_approximation
    {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    (∀ (c : V) (r : ℝ), IsCompact {K : ConvexBody V | (K : Set V) ⊆ Metric.closedBall c r}) ∧
    (∀ K : ConvexBody V, ∃ P : ℕ → ConvexBody V,
      (∀ i, IsPolytope (P i : Set V) ∧ P i ≤ K) ∧ Tendsto P atTop (𝓝 K)) ∧
    (∀ K : ConvexBody V, ∃ Q : ℕ → ConvexBody V,
      (∀ i, IsPolytope (Q i : Set V) ∧ (interior (Q i : Set V)).Nonempty) ∧
      Tendsto Q atTop (𝓝 K)) :=
  ⟨isCompact_bodies_closedBall, exists_inscribed_polytopes, exists_polytopes_withInterior⟩

end A056.Geometry
