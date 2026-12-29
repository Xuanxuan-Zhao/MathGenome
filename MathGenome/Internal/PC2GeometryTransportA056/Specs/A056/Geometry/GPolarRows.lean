import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GPolyData
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GBodyPolar

open scoped RealInnerProductSpace
universe u
namespace A056.Geometry.GPolarRowsSpec

def diamondPolar_convexHull : Prop :=
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (S : Set V),
    diamondPolar (convexHull ℝ S) = {y | ∀ v ∈ S, ⟪y, v⟫ ≤ 1}

def IsPolytope_diamondPolar : Prop :=
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {P : Set V}, IsPolytope P → (0 : V) ∈ interior P → IsPolytope (diamondPolar P)

def normalize_rows : Prop :=
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Finite ι] (a : ι → V) (b : ι → ℝ),
    (0 : V) ∈ interior (rowPolyhedron a b) →
    (∀ i, a i ≠ 0 → 0 < b i) ∧
    rowPolyhedron a b = rowPolyhedron
      (fun i : {i // a i ≠ 0} => (b i.val)⁻¹ • a i.val) (fun _ => 1)

def diamondPolar_rows : Prop :=
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [Nontrivial V] {ι : Type} [Finite ι] (a : ι → V),
    Bornology.IsBounded (rowPolyhedron a (fun _ => 1)) →
    (0 : V) ∈ interior (convexHull ℝ (Set.range a)) ∧
    diamondPolar (rowPolyhedron a (fun _ => 1)) = convexHull ℝ (Set.range a)

end A056.Geometry.GPolarRowsSpec
