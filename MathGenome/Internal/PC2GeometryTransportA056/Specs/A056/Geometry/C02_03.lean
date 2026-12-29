import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GPolyData

open scoped RealInnerProductSpace Pointwise
universe u
namespace A056.Geometry.C02_03Spec

def minkowskiWeylCone : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {K : Set E}, 0 ∈ K →
    (∀ t : ℝ, 0 ≤ t → ∀ x ∈ K, t • x ∈ K) →
    (IsPolyhedron K ↔ ∃ W : Set E, W.Finite ∧ K = (PointedCone.hull ℝ W : Set E))

def minkowskiWeyl : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (P : Set E),
    IsPolyhedron P ∧ P.Nonempty ↔
      ∃ V W : Set E, V.Finite ∧ V.Nonempty ∧ W.Finite ∧
        P = convexHull ℝ V + (PointedCone.hull ℝ W : Set E)

def emptyGenerators : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (W : Set E),
    IsPolyhedron (∅ : Set E) ∧
      convexHull ℝ (∅ : Set E) + (PointedCone.hull ℝ W : Set E) = ∅

def recessionGenerators : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (V W : Set E), V.Finite → V.Nonempty → W.Finite →
    recessionCone (convexHull ℝ V + (PointedCone.hull ℝ W : Set E)) =
      (PointedCone.hull ℝ W : Set E)

def recessionAndLinealityRows : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ι : Type} [Finite ι] (a : ι → E) (b : ι → ℝ), (rowPolyhedron a b).Nonempty →
    recessionCone (rowPolyhedron a b) = rowPolyhedron a 0 ∧
    lineality (rowPolyhedron a b) = {v | ∀ i, ⟪a i, v⟫ = 0}

def homogeneousPolars : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {ι : Type} [Finite ι] (a : ι → E),
    polarCone (rowPolyhedron a 0) = (PointedCone.hull ℝ (Set.range a) : Set E) ∧
    dualCone (rowPolyhedron a 0) = (PointedCone.hull ℝ (-(Set.range a)) : Set E)

def dualCone_conicHull : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (W : Set E),
    dualCone (PointedCone.hull ℝ W : Set E) = {u | ∀ w ∈ W, 0 ≤ ⟪u, w⟫}

end A056.Geometry.C02_03Spec
