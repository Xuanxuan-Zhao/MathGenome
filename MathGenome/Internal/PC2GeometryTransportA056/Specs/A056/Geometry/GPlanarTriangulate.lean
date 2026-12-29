import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GTriangulateComplex

namespace A056.Geometry.Stellar
universe u

def insertPointType : Prop :=
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {C : Set (Set V)} {K : Set V} {v : V}, IsTriangulation C K → v ∈ K →
    ∃ D : Set (Set V), IsTriangulation D K ∧ complexVertices D = insert v (complexVertices C) ∧
      ∀ S, S ∈ D ↔ S = {v} ∨ (S ∈ C ∧ v ∉ S) ∨
        ∃ P ∈ C, v ∈ P ∧ ∃ F ∈ C, F ⊆ P ∧ v ∉ F ∧ S = convexHull ℝ (insert v F)

def triangulateType : Prop :=
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {P : Set V}, P.Finite →
    ∃ D : Set (Set V), IsTriangulation D (convexHull ℝ P) ∧ complexVertices D = P

end A056.Geometry.Stellar
