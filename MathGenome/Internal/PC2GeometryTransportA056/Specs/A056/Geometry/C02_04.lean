import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GPolyData

open scoped RealInnerProductSpace
universe u
namespace A056.Geometry

def activeFace {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Finite ι] (a : ι → V) (b : ι → ℝ) (x : V) : Set V :=
  {y ∈ rowPolyhedron a b | ∀ i ∈ activeIndices a b x, ⟪a i, y⟫ = b i}

namespace C02_04Spec

def activeFaceType := ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Finite ι] (_a : ι → V) (_b : ι → ℝ) (_x : V), Set V

def activeFaceValue {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Finite ι] (a : ι → V) (b : ι → ℝ) (x : V) : Set V :=
  {y ∈ rowPolyhedron a b | ∀ i ∈ activeIndices a b x, ⟪a i, y⟫ = b i}

def activeFace_least : Prop :=
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {ι : Type} [Finite ι] {a : ι → V} {b : ι → ℝ} {x : V}, x ∈ rowPolyhedron a b →
    IsFace (rowPolyhedron a b) (activeFace a b x) ∧ x ∈ activeFace a b x ∧
    ∀ F, IsFace (rowPolyhedron a b) F → x ∈ F → activeFace a b x ⊆ F

def activeFace_interior : Prop :=
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {ι : Type} [Finite ι] {a : ι → V} {b : ι → ℝ} {x : V}, x ∈ rowPolyhedron a b →
    x ∈ intrinsicInterior ℝ (activeFace a b x)

def activeFace_direction : Prop :=
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {ι : Type} [Finite ι] {a : ι → V} {b : ι → ℝ} {x : V}, x ∈ rowPolyhedron a b →
    ∀ v, v ∈ affineDirection (activeFace a b x) ↔
      v ∈ affineDirection (rowPolyhedron a b) ∧ ∀ i ∈ activeIndices a b x, ⟪a i, v⟫ = 0

def face_eq_activeFace : Prop :=
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {ι : Type} [Finite ι] {a : ι → V} {b : ι → ℝ} {F : Set V} {x : V},
    IsFace (rowPolyhedron a b) F → x ∈ intrinsicInterior ℝ F → F = activeFace a b x

def face_exposed : Prop :=
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {P F : Set V}, IsPolyhedron P → IsFace P F → F.Nonempty → ∃ u, F = exposedFace P u

end C02_04Spec
end A056.Geometry
