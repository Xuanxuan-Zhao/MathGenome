import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GPolyData
import MathGenome.Internal.VariationalMethods.VariationalNotes.ConvexGeometry.PolyhedraElimination

open Topology
open scoped RealInnerProductSpace
universe u
namespace A056.Geometry.GPolyRowsSpec

def isPolyhedron_iff_affine : Prop :=
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (P : Set V), IsPolyhedron P ↔ VariationalNotes.ConvexGeometry.IsPolyhedron P

def isClosed : Prop :=
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {P : Set V}, IsPolyhedron P → IsClosed P

def convex : Prop :=
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {P : Set V}, IsPolyhedron P → Convex ℝ P

def eventually_strict_inactive : Prop :=
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Finite ι] {a : ι → V} {b : ι → ℝ} {x : V}, x ∈ rowPolyhedron a b →
      ∀ᶠ y in 𝓝 x, ∀ i, i ∉ activeIndices a b x → ⟪a i, y⟫ < b i

end A056.Geometry.GPolyRowsSpec
