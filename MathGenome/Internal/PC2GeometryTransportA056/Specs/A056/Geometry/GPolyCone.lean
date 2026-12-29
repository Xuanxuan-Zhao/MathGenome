import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GPolyData

universe u
namespace A056.Geometry.GPolyConeSpec

def polyhedralCone_iff : Prop :=
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {K : Set V}, 0 ∈ K →
    (∀ (t : ℝ), 0 ≤ t → ∀ x ∈ K, t • x ∈ K) →
    (IsPolyhedron K ↔ ∃ S : Set V, S.Finite ∧ K = (PointedCone.hull ℝ S : Set V))

end A056.Geometry.GPolyConeSpec
