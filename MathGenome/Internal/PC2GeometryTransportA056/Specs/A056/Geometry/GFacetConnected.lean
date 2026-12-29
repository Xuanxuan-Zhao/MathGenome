import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GFanData

universe u
namespace A056.Geometry.GFacetConnectedSpec

def tangentCone_edges : Prop :=
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {P : Set V} {x : V}, IsFullPolytope P → x ∈ P.extremePoints ℝ →
    tangentCone P x = (PointedCone.hull ℝ
      {d | ∃ E y, IsEdge P E ∧ x ∈ E ∧ y ∈ E ∧ d = y - x} : Set V)

def facet_connected : Prop :=
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (K : ConvexBody V), 2 ≤ Module.finrank ℝ V → IsFullPolytope (K : Set V) →
    (unitFacetNormals K).Nonempty ∧
    ∀ i j : unitFacetNormals K, Relation.ReflTransGen (RidgeAdjacent K) i j

end A056.Geometry.GFacetConnectedSpec
