import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GPolyData

open scoped Pointwise
universe u
namespace A056.Geometry.GPolyGeneratorsSpec

def polyhedron_generators : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {P : Set E}, IsPolyhedron P →
    ∃ V W : Set E, V.Finite ∧ W.Finite ∧ (V = ∅ ↔ P = ∅) ∧
      P = convexHull ℝ V + (PointedCone.hull ℝ W : Set E)

def isPolyhedron_convexHull_add_conicHull : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {V W : Set E}, V.Finite → W.Finite →
      IsPolyhedron (convexHull ℝ V + (PointedCone.hull ℝ W : Set E))

end A056.Geometry.GPolyGeneratorsSpec
