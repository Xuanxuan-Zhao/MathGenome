import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GPolyData

open scoped RealInnerProductSpace
universe u
namespace A056.Geometry.C02_05Spec

def cones : Prop :=
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {ι : Type} [Finite ι] (a : ι → V) (b : ι → ℝ) (x : V), x ∈ rowPolyhedron a b →
    tangentCone (rowPolyhedron a b) x =
      (PointedCone.hull ℝ ((fun y => y - x) '' rowPolyhedron a b) : Set V) ∧
    tangentCone (rowPolyhedron a b) x =
      {v | ∀ i ∈ activeIndices a b x, ⟪a i, v⟫ ≤ 0} ∧
    IsClosed (tangentCone (rowPolyhedron a b) x) ∧
    normalCone (rowPolyhedron a b) x =
      (PointedCone.hull ℝ (a '' activeIndices a b x) : Set V)

end A056.Geometry.C02_05Spec
