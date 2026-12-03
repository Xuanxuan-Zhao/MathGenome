import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Topology.Models
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Topology.GraphFundamentalGroup
import Mathlib.AlgebraicTopology.SimplicialSet.Degenerate
import Mathlib.GroupTheory.PresentedGroup

/-! The axis edges and their relations in the diagonal of a bisimplicial set. -/

noncomputable section

open CategoryTheory Opposite P202.Cellular
open scoped Simplicial

universe u

namespace KTheoryFoundations.BisimplicialAxisSpec

open TopologyModelSpec (BisimplicialSet bisimplicialDiagonal)

/-- Simplices in bidegree `(p,q)`. -/
abbrev BiSimplex (X : BisimplicialSet.{u}) (p q : ℕ) := X.obj (op ⦋p⦌, op ⦋q⦌)

/-- Restriction along a simplex operator in each coordinate. -/
def biPull (X : BisimplicialSet.{u}) {p' q' p q : ℕ}
    (f : ⦋p'⦌ ⟶ ⦋p⦌) (g : ⦋q'⦌ ⟶ ⦋q⦌) (a : BiSimplex X p q) :
    BiSimplex X p' q' :=
  X.map (show (op ⦋p⦌,op ⦋q⦌) ⟶ (op ⦋p'⦌,op ⦋q'⦌) from (f.op,g.op)) a

def horizontalFace {X : BisimplicialSet.{u}} {p q : ℕ} (i : Fin (p + 2)) :
    BiSimplex X (p + 1) q → BiSimplex X p q :=
  X.map (show (op ⦋p + 1⦌, op ⦋q⦌) ⟶ (op ⦋p⦌, op ⦋q⦌) from
    ((SimplexCategory.δ i).op, 𝟙 _))

def verticalFace {X : BisimplicialSet.{u}} {p q : ℕ} (i : Fin (q + 2)) :
    BiSimplex X p (q + 1) → BiSimplex X p q :=
  X.map (show (op ⦋p⦌, op ⦋q + 1⦌) ⟶ (op ⦋p⦌, op ⦋q⦌) from
    (𝟙 _, (SimplexCategory.δ i).op))

abbrev BiEdge (X : BisimplicialSet.{u}) := BiSimplex X 1 0 ⊕ BiSimplex X 0 1

def biEndpoints (X : BisimplicialSet.{u}) : EdgeEndpoints (BiSimplex X 0 0) (BiEdge X) :=
  ⟨Sum.elim (horizontalFace 1) (verticalFace 1), Sum.elim (horizontalFace 0) (verticalFace 0)⟩

def horizontalDegeneracy {X : BisimplicialSet.{u}} {p q : ℕ} (i : Fin (p + 1)) :
    BiSimplex X p q → BiSimplex X (p + 1) q :=
  X.map (show (op ⦋p⦌, op ⦋q⦌) ⟶ (op ⦋p + 1⦌, op ⦋q⦌) from
    ((SimplexCategory.σ i).op, 𝟙 _))

def verticalDegeneracy {X : BisimplicialSet.{u}} {p q : ℕ} (i : Fin (q + 1)) :
    BiSimplex X p q → BiSimplex X p (q + 1) :=
  X.map (show (op ⦋p⦌, op ⦋q⦌) ⟶ (op ⦋p⦌, op ⦋q + 1⦌) from
    (𝟙 _, (SimplexCategory.σ i).op))

/-- The axis edges as actual diagonal simplices, by making the unused
coordinate constant. -/
def biDiagonalEdge (X : BisimplicialSet.{u}) (a : BiEdge X) :
    (bisimplicialDiagonal.obj X) _⦋1⦌ :=
  a.elim (verticalDegeneracy 0) (horizontalDegeneracy 0)

/-- The two oriented boundary routes of each square are equated. Along
an axis, a triangle has the usual consecutive-edge relation. -/
def biRelators (X : BisimplicialSet.{u}) (T : Set (BiEdge X)) : Set (FreeGroup (BiEdge X)) :=
  let h := fun a : BiSimplex X 1 0 ↦ FreeGroup.of (Sum.inl a : BiEdge X)
  let v := fun a : BiSimplex X 0 1 ↦ FreeGroup.of (Sum.inr a : BiEdge X)
  FreeGroup.of '' T ∪
  Set.range (fun a : BiSimplex X 0 0 ↦ h (horizontalDegeneracy 0 a)) ∪
  Set.range (fun a : BiSimplex X 0 0 ↦ v (verticalDegeneracy 0 a)) ∪
  Set.range (fun a : BiSimplex X 2 0 ↦
    h (horizontalFace 0 a) * h (horizontalFace 2 a) * (h (horizontalFace 1 a))⁻¹) ∪
  Set.range (fun a : BiSimplex X 0 2 ↦
    v (verticalFace 0 a) * v (verticalFace 2 a) * (v (verticalFace 1 a))⁻¹) ∪
  Set.range (fun a : BiSimplex X 1 1 ↦
    v (horizontalFace 0 a) * h (verticalFace 1 a) *
      (h (verticalFace 0 a) * v (horizontalFace 1 a))⁻¹)

/-- Endpoints of a simplicial edge, in order of traversal. -/
def simplicialEnds (X : SSet.{u}) : EdgeEndpoints (X _⦋0⦌) (X _⦋1⦌) :=
  ⟨X.δ 1, X.δ 0⟩

section SimplicialRelators

variable (X : SSet.{u})

def simplexTriangleWord (a : X _⦋2⦌) : FreeGroup (X _⦋1⦌) :=
  FreeGroup.of (X.δ 0 a) * FreeGroup.of (X.δ 2 a) * (FreeGroup.of (X.δ 1 a))⁻¹

def deadEdges (T : Set (X _⦋1⦌)) : Set (X _⦋1⦌) :=
  T ∪ X.degenerate 1

def simplexRelators (T : Set (X _⦋1⦌)) : Set (FreeGroup (X _⦋1⦌)) :=
  FreeGroup.of '' deadEdges X T ∪ Set.range (simplexTriangleWord X)

end SimplicialRelators

def biPullIdentity : Prop :=
  ∀ (X : BisimplicialSet.{u}) {p q : ℕ} (a : BiSimplex X p q),
    biPull X (𝟙 ⦋p⦌) (𝟙 ⦋q⦌) a = a

def biPullComposition : Prop :=
  ∀ (X : BisimplicialSet.{u}) {p'' q'' p' q' p q : ℕ}
    (f : ⦋p''⦌ ⟶ ⦋p'⦌) (g : ⦋q''⦌ ⟶ ⦋q'⦌)
    (f' : ⦋p'⦌ ⟶ ⦋p⦌) (g' : ⦋q'⦌ ⟶ ⦋q⦌) (a : BiSimplex X p q),
    biPull X f g (biPull X f' g' a) = biPull X (f ≫ f') (g ≫ g') a

def axisEndpoints : Prop :=
  ∀ (X : BisimplicialSet.{u}) (a : BiEdge X),
    (simplicialEnds (bisimplicialDiagonal.obj X)).source (biDiagonalEdge X a) =
        (biEndpoints X).source a ∧
    (simplicialEnds (bisimplicialDiagonal.obj X)).target (biDiagonalEdge X a) =
        (biEndpoints X).target a

def axisSpanningTree : Prop :=
  ∀ (X : BisimplicialSet.{u}) (T : Set (BiEdge X)),
    (biEndpoints X).IsSpanningTree T →
    (simplicialEnds (bisimplicialDiagonal.obj X)).IsSpanningTree (biDiagonalEdge X '' T) ∧
    ∃ e : T ≃ (biDiagonalEdge X '' T : Set _),
      ∀ a : T, (e a).val = biDiagonalEdge X a.val

def axisPresentation : Prop :=
  ∀ (X : BisimplicialSet.{u}) (T : Set (BiEdge X)),
    ∃ φ : PresentedGroup (biRelators X T) →*
        PresentedGroup (simplexRelators (bisimplicialDiagonal.obj X) (biDiagonalEdge X '' T)),
      ∀ a : BiEdge X, φ (PresentedGroup.of a) = PresentedGroup.of (biDiagonalEdge X a)

/-- The route traverses the bottom edge first, so that the right edge is
on the left in the product. -/
def diagonalEdgeFactorization : Prop :=
  ∀ (X : BisimplicialSet.{u}) (T : Set (BiEdge X)) (a : BiSimplex X 1 1),
    let g : (bisimplicialDiagonal.obj X) _⦋1⦌ →
        PresentedGroup (simplexRelators (bisimplicialDiagonal.obj X) (biDiagonalEdge X '' T)) :=
      PresentedGroup.of
    g a = g (biDiagonalEdge X (.inr (horizontalFace 0 a))) *
      g (biDiagonalEdge X (.inl (verticalFace 1 a)))

def BiSimplexType := type_of% (@BiSimplex)
def biPullType := type_of% (@biPull)
def horizontalFaceType := type_of% (@horizontalFace)
def verticalFaceType := type_of% (@verticalFace)
def BiEdgeType := type_of% (@BiEdge)
def biEndpointsType := type_of% (@biEndpoints)
def horizontalDegeneracyType := type_of% (@horizontalDegeneracy)
def verticalDegeneracyType := type_of% (@verticalDegeneracy)
def biDiagonalEdgeType := type_of% (@biDiagonalEdge)
def biRelatorsType := type_of% (@biRelators)
def simplicialEndsType := type_of% (@simplicialEnds)
def simplexTriangleWordType := type_of% (@simplexTriangleWord)
def deadEdgesType := type_of% (@deadEdges)
def simplexRelatorsType := type_of% (@simplexRelators)

end KTheoryFoundations.BisimplicialAxisSpec
