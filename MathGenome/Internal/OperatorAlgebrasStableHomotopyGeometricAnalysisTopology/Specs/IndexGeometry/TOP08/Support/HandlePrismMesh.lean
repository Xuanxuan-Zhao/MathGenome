import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.HandleBlockGeometry
noncomputable section
namespace IndexGeometry.TOP08.HandleBlockGeometry
open Set P202.Cellular Subdivision Structures
variable {X : Type} [TopologicalSpace X]

/-- Finite smooth simplex data before choosing characteristic maps. -/
structure Simplices (X : Type) [TopologicalSpace X] where
  V : Type
  K : Structures.Complex V
  finite : K.faces.Finite
  h : Triangulation K X

namespace Simplices
variable (P : Simplices X)

def carries (D : Set X) : Prop :=
  IsClosed D ∧ ∃ L : Structures.Complex P.V, L.faces ⊆ P.K.faces ∧
    ∀ x : ↥(realization P.K), x.val ∈ realization L ↔ P.h x ∈ D

/-- Local affine subdivision over the entire embedded piece. -/
def Fits {Y : Type} [TopologicalSpace Y] (H : Simplices Y) (f : Y → X) : Prop :=
  Topology.IsEmbedding f ∧ P.carries (range f) ∧
  ∀ s ∈ P.K.faces,
    (∀ x : ↥(realization P.K), x.val ∈ faceSet s → P.h x ∈ range f) →
    ∃ t ∈ H.K.faces, ∃ a : (P.V → ℝ) →ᵃ[ℝ] (H.V → ℝ),
      ∀ y, (P.h.symm (f y)).val ∈ faceSet s →
        (H.h.symm y).val ∈ faceSet t ∧ a (P.h.symm (f y)).val = (H.h.symm y).val
end Simplices

open scoped unitInterval
namespace Panels
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def productPatch (a : Patch X E) : Patch (X × I) (E × ℝ) :=
  ⟨Prod.fst ⁻¹' a.dom, fun z => (a.coord z.1,z.2.val)⟩
end Panels
open Panels

/-- Both ends, all vertical subcomplexes, and coordinates on the original prisms. -/
structure CylinderMesh (B : Simplices X) extends Simplices (X × I) where
  ends : ∀ t : I, t = 0 ∨ t = 1 → toSimplices.carries {z | z.2 = t}
  vertical : ∀ D : Set X, B.carries D → toSimplices.carries {z | z.1 ∈ D}
  affine : ∀ s ∈ K.faces, ∃ t ∈ B.K.faces,
    ∃ a : (V → ℝ) →ᵃ[ℝ] ((B.V → ℝ) × ℝ),
      ∀ x : ↥(realization K), x.val ∈ faceSet s →
        (B.h.symm (h x).1).val ∈ faceSet t ∧ a x.val = ((B.h.symm (h x).1).val,(h x).2.val)
  regular : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {A : Set (Patch X F)},
    SmoothTriangulation A B.K B.h → SmoothTriangulation (productPatch '' A) K h

def cylinderSpec : Prop :=
  ∀ {X : Type} [TopologicalSpace X] (B : Simplices X), Nonempty (CylinderMesh B)

def transferSpec : Prop :=
  ∀ {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {P : Simplices X} {H : Simplices Y} {f : Y → X} {D : Set Y},
    P.Fits H f → H.carries D → P.carries (f '' D)

/-- One CW realization works simultaneously for all marks and embedded prisms. -/
def realizationSpec : Prop :=
  ∀ {X : Type} [TopologicalSpace X] [T2Space X] (P : Simplices X),
    ∃ (_ : CWStructure X) (Q : Tri X),
      (⟨Q.V,Q.K,Q.finite,Q.h⟩ : Simplices X) = P ∧
      (∀ D, P.carries D → CellularSet D) ∧
      ∀ (S : Set X) (R : ProductRegion X) (B : Simplices ↥R.base) (H : CylinderMesh B),
        B.carries {x | x.val ∈ S} → P.Fits H.toSimplices R.map →
          Nonempty (Prism Q S R)
end IndexGeometry.TOP08.HandleBlockGeometry
