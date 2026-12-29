import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GPolyData
import Mathlib.LinearAlgebra.AffineSpace.Independent
import Mathlib.Data.Set.Card

noncomputable section
universe u
namespace A056.Geometry

/- Cells are geometric subsets, so a face shared by several cells occurs once.
The empty family is permitted, in particular for restrictions to the empty face. -/
def IsPolytopeComplex {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (C : Set (Set V)) : Prop :=
  C.Finite ∧
  (∀ P ∈ C, IsPolytope P ∧ P.Nonempty) ∧
  (∀ P ∈ C, ∀ F : Set V, IsFace P F → F.Nonempty → F ∈ C) ∧
  (∀ P ∈ C, ∀ Q ∈ C, P ∩ Q = ∅ ∨ (IsFace P (P ∩ Q) ∧ IsFace Q (P ∩ Q)))

def complexSupport {V : Type u} (C : Set (Set V)) : Set V :=
  ⋃₀ C

def complexVertices {V : Type u} (C : Set (Set V)) : Set V :=
  {x | {x} ∈ C}

def complexFaceCount {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (C : Set (Set V)) (k : ℕ) : ℕ :=
  {F ∈ C | affineDim F = k}.ncard

def IsSimplex {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (P : Set V) : Prop :=
  ∃ S : Set V, S.Finite ∧ S.Nonempty ∧ AffineIndependent ℝ (fun x : S => (x : V)) ∧
    P = convexHull ℝ S

def IsSubcomplex {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (D C : Set (Set V)) : Prop :=
  IsPolytopeComplex D ∧ IsPolytopeComplex C ∧ D ⊆ C

def IsTriangulation {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (C : Set (Set V)) (P : Set V) : Prop :=
  IsPolytopeComplex C ∧ (∀ F ∈ C, IsSimplex F) ∧ complexSupport C = P

def IsTriangulationRespecting {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (C : Set (Set V)) (P : Set V) (faces : Set (Set V)) : Prop :=
  IsTriangulation C P ∧
  ∀ F ∈ faces, ∃ D : Set (Set V), IsSubcomplex D C ∧ complexSupport D = F

namespace GComplexDataSpec

def IsPolytopeComplexType := ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V], Set (Set V) → Prop

def complexSupportType := ∀ {V : Type u}, Set (Set V) → Set V

def complexVerticesType := ∀ {V : Type u}, Set (Set V) → Set V

def complexFaceCountType := ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V], Set (Set V) → ℕ → ℕ

def IsSimplexType := ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V], Set V → Prop

def IsSubcomplexType := ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V], Set (Set V) → Set (Set V) → Prop

def IsTriangulationType := ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V], Set (Set V) → Set V → Prop

def IsTriangulationRespectingType := ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V], Set (Set V) → Set V → Set (Set V) → Prop

end GComplexDataSpec
end A056.Geometry
