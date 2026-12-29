import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GPolyData

open scoped RealInnerProductSpace
universe u
namespace A056.Geometry.C02_02Spec

def vertex_iff_active_kernel : Prop :=
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Finite ι] {a : ι → V} {b : ι → ℝ} {x : V},
    x ∈ rowPolyhedron a b →
    (x ∈ (rowPolyhedron a b).extremePoints ℝ ↔
      {v ∈ affineDirection (rowPolyhedron a b) |
        ∀ i ∈ activeIndices a b x, ⟪a i, v⟫ = 0} = ({0} : Set V))

def finite_vertices : Prop :=
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {P : Set V}, IsPolyhedron P → (P.extremePoints ℝ).Finite

def polytope_eq_convexHull_vertices : Prop :=
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {P : Set V}, IsPolytope P → P.Nonempty →
      P = convexHull ℝ (P.extremePoints ℝ)

end A056.Geometry.C02_02Spec
