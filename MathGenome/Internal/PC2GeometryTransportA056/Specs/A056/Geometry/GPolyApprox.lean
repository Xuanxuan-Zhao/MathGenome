import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GPolyData
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GBodies

open Filter Topology
universe u
namespace A056.Geometry.GPolyApproxSpec

def inscribed : Prop :=
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (K : ConvexBody V), ∃ P : ℕ → ConvexBody V,
      (∀ i, IsPolytope (P i : Set V) ∧ P i ≤ K) ∧ Tendsto P atTop (𝓝 K)

def withInterior : Prop :=
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (K : ConvexBody V), ∃ P : ℕ → ConvexBody V,
      (∀ i, IsPolytope (P i : Set V) ∧ (interior (P i : Set V)).Nonempty) ∧
      Tendsto P atTop (𝓝 K)

def nested : Prop :=
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {K L : ConvexBody V}, K ≤ L → ∃ P Q : ℕ → ConvexBody V,
      (∀ i, P i ≤ Q i ∧ IsPolytope (P i : Set V) ∧ (interior (P i : Set V)).Nonempty ∧
        IsPolytope (Q i : Set V) ∧ (interior (Q i : Set V)).Nonempty) ∧
      Tendsto P atTop (𝓝 K) ∧ Tendsto Q atTop (𝓝 L)

end A056.Geometry.GPolyApproxSpec
