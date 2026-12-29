import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GPolyData

open scoped RealInnerProductSpace Pointwise
universe u
namespace A056.Geometry.GRecessionSpec

def recessionCone_rowPolyhedron : Prop :=
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Finite ι] (a : ι → V) (b : ι → ℝ),
    (rowPolyhedron a b).Nonempty →
    recessionCone (rowPolyhedron a b) = rowPolyhedron a 0

def lineality_rowPolyhedron : Prop :=
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Finite ι] (a : ι → V) (b : ι → ℝ),
    (rowPolyhedron a b).Nonempty →
    lineality (rowPolyhedron a b) = {v | ∀ i, ⟪a i, v⟫ = 0}

def recessionCone_convexHull_add_conicHull : Prop :=
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (S W : Set V), S.Finite → S.Nonempty → W.Finite →
    recessionCone (convexHull ℝ S + (PointedCone.hull ℝ W : Set V)) =
      (PointedCone.hull ℝ W : Set V)

end A056.Geometry.GRecessionSpec
