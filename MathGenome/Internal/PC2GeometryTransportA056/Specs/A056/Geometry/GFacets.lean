import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GPolyData

open scoped RealInnerProductSpace
universe u
namespace A056.Geometry

def IsIrredundantPresentation {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Finite ι] (P : Set V) (a : ι → V) (b : ι → ℝ) : Prop :=
  (∀ x, x ∈ P ↔ x ∈ affineSpan ℝ P ∧ x ∈ rowPolyhedron a b) ∧
  ∀ i, ∃ y ∈ affineSpan ℝ P, b i < ⟪a i, y⟫ ∧ ∀ j, j ≠ i → ⟪a j, y⟫ ≤ b j

namespace GFacetsSpec

def presentationType := ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Finite ι] (_P : Set V) (_a : ι → V) (_b : ι → ℝ), Prop

def presentationValue {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Finite ι] (P : Set V) (a : ι → V) (b : ι → ℝ) : Prop :=
  (∀ x, x ∈ P ↔ x ∈ affineSpan ℝ P ∧ x ∈ rowPolyhedron a b) ∧
  ∀ i, ∃ y ∈ affineSpan ℝ P, b i < ⟪a i, y⟫ ∧ ∀ j, j ≠ i → ⟪a j, y⟫ ≤ b j

def delete_redundant_rows : Prop :=
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {ι : Type} [Finite ι] {a : ι → V} {b : ι → ℝ} {P : Set V},
    (∀ x, x ∈ P ↔ x ∈ affineSpan ℝ P ∧ x ∈ rowPolyhedron a b) →
    ∃ S : Set ι, IsIrredundantPresentation P (fun i : S => a i) (fun i : S => b i)

def facet_bijection : Prop :=
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {ι : Type} [Finite ι] {a : ι → V} {b : ι → ℝ} {P : Set V},
    IsPolyhedron P → P.Nonempty → IsIrredundantPresentation P a b →
    Set.BijOn (fun i => {x ∈ P | ⟪a i, x⟫ = b i}) Set.univ {F | IsFacet P F}

def exists_containing_facet : Prop :=
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {P F : Set V}, IsPolyhedron P → IsFace P F → F.Nonempty → F ≠ P →
    ∃ G, IsFacet P G ∧ F ⊆ G

def affine_no_facet : Prop :=
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (S : AffineSubspace ℝ V) (F : Set V), ¬ IsFacet (S : Set V) F

def face_trans : Prop :=
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {P F G : Set V}, IsFace P F → IsFace F G → IsFace P G

def face_nested : Prop :=
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {P F G : Set V}, IsFace P F → IsFace P G → G ⊆ F → IsFace F G

def face_polyhedral : Prop :=
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {P F : Set V}, IsPolyhedron P → IsFace P F → IsPolyhedron F

end GFacetsSpec
end A056.Geometry
