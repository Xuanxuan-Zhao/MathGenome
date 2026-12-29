import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GFanData
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GFacets

open Filter Topology
universe u
namespace A056.Geometry.GFanPerturbSpec

def perturb : Prop :=
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {ι : Type} [Finite ι] (a : ι → V) (b : ι → ℝ),
    2 ≤ Module.finrank ℝ V → Function.Injective a → (∀ i, ‖a i‖ = 1) →
    IsFullPolytope (rowPolyhedron a b) →
    IsIrredundantPresentation (rowPolyhedron a b) a b →
    ∃ᶠ c in 𝓝 b, IsSimplePolytope (rowPolyhedron a c) ∧
      IsIrredundantPresentation (rowPolyhedron a c) a c ∧
      ∀ x ∈ (rowPolyhedron a c).extremePoints ℝ,
        ∃ y ∈ (rowPolyhedron a b).extremePoints ℝ,
          normalCone (rowPolyhedron a c) x ⊆ normalCone (rowPolyhedron a b) y

def stable : Prop :=
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {ι : Type} [Finite ι] (a : ι → V) (b : ι → ℝ),
    2 ≤ Module.finrank ℝ V → Function.Injective a → (∀ i, ‖a i‖ = 1) →
    IsSimplePolytope (rowPolyhedron a b) →
    IsIrredundantPresentation (rowPolyhedron a b) a b →
    ∀ᶠ c in 𝓝 b, IsSimplePolytope (rowPolyhedron a c) ∧
      IsIrredundantPresentation (rowPolyhedron a c) a c ∧
      SameNormalFan (rowPolyhedron a b) (rowPolyhedron a c) ∧
      activeIndices a b '' (rowPolyhedron a b).extremePoints ℝ =
        activeIndices a c '' (rowPolyhedron a c).extremePoints ℝ

def actualOpen : Prop :=
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (K : ConvexBody V), 2 ≤ Module.finrank ℝ V → IsSimplePolytope (K : Set V) →
      IsOpen (actualSupportVectors K)

end A056.Geometry.GFanPerturbSpec
