import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_OMin
import Mathlib.Analysis.Convex.SimplicialComplex.Basic

namespace Specs.JointGeometry.GEO13_Complexes

open Set GEO13_OMin
open scoped BigOperators

universe u v w

noncomputable section

/-- A geometric simplicial complex with finitely many faces in a finite coordinate space. -/
structure FiniteSimplicialComplex (F : Type u) [Field F] [LinearOrder F] (n : ℕ)
    extends Geometry.SimplicialComplex F (Fin n → F) where
  finite_faces : faces.Finite

variable {F : Type u} [Field F] [LinearOrder F] {m n k : ℕ}

/-- Every coordinate of every vertex is the image of a rational number in the field. -/
def FiniteSimplicialComplex.HasRationalVertices (K : FiniteSimplicialComplex F n) : Prop :=
  ∀ x ∈ K.toSimplicialComplex.vertices, ∀ j, ∃ q : ℚ, (q : F) = x j

/-- The realization is the union of the closed simplices. -/
def FiniteSimplicialComplex.realization (K : FiniteSimplicialComplex F n) :
    Set (Fin n → F) :=
  K.toSimplicialComplex.space

/-- The open simplex consists of points with strictly positive barycentric weights. -/
def openSimplex (s : Finset (Fin n → F)) : Set (Fin n → F) :=
  {x | ∃ w : (Fin n → F) → F,
    (∀ y ∈ s, 0 < w y) ∧ (∑ y ∈ s, w y) = 1 ∧ (∑ y ∈ s, w y • y) = x}

/-- A union of open simplices indexed by a collection of faces. -/
def openFaceUnion (S : Set (Finset (Fin n → F))) : Set (Fin n → F) :=
  ⋃ s ∈ S, openSimplex s

/-- The empty complex has no faces, including in ambient dimension zero. -/
def FiniteSimplicialComplex.empty (F : Type u) [Field F] [LinearOrder F] (n : ℕ) :
    FiniteSimplicialComplex F n where
  toSimplicialComplex := ⊥
  finite_faces := finite_empty

/-- Homeomorphisms between subspaces of coordinate powers with their product order topologies. -/
abbrev CoordinateHomeomorph (D : Set (Fin m → F)) (A : Set (Fin n → F)) : Type u :=
  letI := GEO13_RCF.coordinateTopology F m
  letI := GEO13_RCF.coordinateTopology F n
  D ≃ₜ A

variable [IsStrictOrderedRing F] [IsRealClosed F]

/-- The map has definable graph and each marking is the image of a union of the allowed faces. -/
def IsCompatibleFaceHomeomorph (E : Expansion.{u, v, w} F)
    {D : Set (Fin m → F)} {A : Set (Fin n → F)}
    (h : CoordinateHomeomorph D A) (S : Set (Finset (Fin m → F)))
    (B : Fin k → Set (Fin n → F)) : Prop :=
  DefinableMap E (fun x : D => (h x).val) ∧
    ∀ i, ∃ T ⊆ S,
      (fun x : D => (h x).val) '' (Subtype.val ⁻¹' openFaceUnion T) = B i

/-- A compatible triangulation by the full realization of a rational complex. -/
def CompatibleTriangulation (E : Expansion.{u, v, w} F)
    (K : FiniteSimplicialComplex F m) (A : Set (Fin n → F))
    (B : Fin k → Set (Fin n → F)) : Prop :=
  K.HasRationalVertices ∧ ∃ h : CoordinateHomeomorph K.realization A,
    IsCompatibleFaceHomeomorph E h K.faces B

/-- A compatible triangulation with domain the union of the selected open faces. -/
def CompatibleTriangulationOn (E : Expansion.{u, v, w} F)
    (K : FiniteSimplicialComplex F m) (S : Set (Finset (Fin m → F)))
    (A : Set (Fin n → F)) (B : Fin k → Set (Fin n → F)) : Prop :=
  K.HasRationalVertices ∧ S ⊆ K.faces ∧ ∃ h : CoordinateHomeomorph (openFaceUnion S) A,
    IsCompatibleFaceHomeomorph E h S B

section BindingTypes

set_option linter.checkUnivs false

def finiteSimplicialComplexType :=
  ∀ (F : Type u) [Field F] [LinearOrder F], ℕ → Type u
abbrev finiteSimplicialComplexValue : finiteSimplicialComplexType.{u} :=
  FiniteSimplicialComplex
def hasRationalVerticesType :=
  ∀ {F : Type u} [Field F] [LinearOrder F] {n : ℕ}, FiniteSimplicialComplex F n → Prop
def realizationType :=
  ∀ {F : Type u} [Field F] [LinearOrder F] {n : ℕ},
    FiniteSimplicialComplex F n → Set (Fin n → F)
def openSimplexType :=
  ∀ {F : Type u} [Field F] [LinearOrder F] {n : ℕ}, Finset (Fin n → F) → Set (Fin n → F)
def openFaceUnionType :=
  ∀ {F : Type u} [Field F] [LinearOrder F] {n : ℕ},
    Set (Finset (Fin n → F)) → Set (Fin n → F)
def emptyComplexType :=
  ∀ (F : Type u) [Field F] [LinearOrder F] (n : ℕ), FiniteSimplicialComplex F n
def coordinateHomeomorphType :=
  ∀ {F : Type u} [LinearOrder F] {m n : ℕ},
    Set (Fin m → F) → Set (Fin n → F) → Type u
def isCompatibleFaceHomeomorphType :=
  ∀ {F : Type u} [Field F] [LinearOrder F] {m n k : ℕ}
    [IsStrictOrderedRing F] [IsRealClosed F]
    (_E : Expansion.{u, v, w} F) {D : Set (Fin m → F)} {A : Set (Fin n → F)},
    CoordinateHomeomorph D A → Set (Finset (Fin m → F)) → (Fin k → Set (Fin n → F)) → Prop
def compatibleTriangulationType :=
  ∀ {F : Type u} [Field F] [LinearOrder F] {m n k : ℕ}
    [IsStrictOrderedRing F] [IsRealClosed F] (_E : Expansion.{u, v, w} F),
    FiniteSimplicialComplex F m → Set (Fin n → F) → (Fin k → Set (Fin n → F)) → Prop
def compatibleTriangulationOnType :=
  ∀ {F : Type u} [Field F] [LinearOrder F] {m n k : ℕ}
    [IsStrictOrderedRing F] [IsRealClosed F] (_E : Expansion.{u, v, w} F),
    FiniteSimplicialComplex F m → Set (Finset (Fin m → F)) → Set (Fin n → F) →
      (Fin k → Set (Fin n → F)) → Prop

def openFaceUnionFacesStatement : Prop :=
  ∀ {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {n : ℕ} (K : FiniteSimplicialComplex F n), openFaceUnion K.faces = K.realization

end BindingTypes

end

end Specs.JointGeometry.GEO13_Complexes
