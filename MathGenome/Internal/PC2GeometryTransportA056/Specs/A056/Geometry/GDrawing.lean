import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.EuclideanData
import MathGenome.Internal.FiniteCombinatorics.Specs.FiniteCombinatorics.Graph.Plane.Foundations
import Mathlib.Topology.Algebra.Module.Equiv.Pi
import Mathlib.Data.Set.Card

noncomputable section
universe u
namespace A056
open Specs.FiniteCombinatorics.Graph.Plane.Foundations

/-- Linear coordinates for the plane, preserving topology and straight segments. -/
def planeCoordinates : E 2 ≃L[ℝ] (ℝ × ℝ) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).trans
    (ContinuousLinearEquiv.finTwoArrow ℝ ℝ)

/-- An arbitrary polygonal drawing. An edge has one image, independent of orientation. -/
structure PlaneDrawing {V : Type u} [Finite V] (G : SimpleGraph V) where
  point : V → Point
  point_injective : Function.Injective point
  edge : G.edgeSet → Set Point
  edge_arc : ∀ (a b : V) (h : G.Adj a b),
    IsSimplePolygonalArc (point a) (point b) (edge ⟨s(a, b), h⟩)

namespace PlaneDrawing
variable {V : Type u} [Finite V] {G : SimpleGraph V} (D : PlaneDrawing G)

/-- Remove just the two endpoints, even before imposing goodness. -/
def edgeInterior (e : G.edgeSet) : Set Point :=
  D.edge e \ D.point '' {v | v ∈ e.val}

/-- Straight subsegments through the point with nonparallel directions.
This description is independent of subdivisions of either arc. -/
def TransverseAt (e f : G.edgeSet) (x : Point) : Prop :=
  ∃ a b c d : Point, segment ℝ a b ⊆ D.edge e ∧ segment ℝ c d ⊆ D.edge f ∧
    x ∈ openSegment ℝ a b ∧ x ∈ openSegment ℝ c d ∧
    (b.1 - a.1) * (d.2 - c.2) ≠ (b.2 - a.2) * (d.1 - c.1)

/-- GEO-04, D03.02. At every meeting of distinct edge interiors the two
edges have four distinct endpoints and no third edge passes through. -/
def Good : Prop :=
  (∀ (e : G.edgeSet) (v : V), D.point v ∉ D.edgeInterior e) ∧
  ∀ e f : G.edgeSet, e ≠ f → ∀ x ∈ D.edgeInterior e ∩ D.edgeInterior f,
    (∀ v : V, v ∈ e.val → v ∉ f.val) ∧ D.TransverseAt e f x ∧
    ∀ g : G.edgeSet, x ∈ D.edgeInterior g → g = e ∨ g = f

def crossings : Set Point :=
  {x | ∃ e f : G.edgeSet, e ≠ f ∧ x ∈ D.edgeInterior e ∩ D.edgeInterior f}

/-- Count locations, including all crossings of a fixed pair in a good drawing. -/
def crossingCount : ℕ := D.crossings.ncard

end PlaneDrawing

namespace GDrawingSpec

def planeCoordinatesType := E 2 ≃L[ℝ] (ℝ × ℝ)
def planeCoordinatesValue : planeCoordinatesType :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).trans
    (ContinuousLinearEquiv.finTwoArrow ℝ ℝ)

def PlaneDrawingType := ∀ {V : Type u} [Finite V], SimpleGraph V → Type u
def PlaneDrawingValue : PlaneDrawingType.{u} := fun {_} [_] G => PlaneDrawing G

def edgeInteriorType := ∀ {V : Type u} [Finite V] {G : SimpleGraph V},
  PlaneDrawing G → G.edgeSet → Set Point
def edgeInteriorValue : edgeInteriorType.{u} := fun {_} [_] {_} D e =>
  D.edge e \ D.point '' {v | v ∈ e.val}

def TransverseAtType := ∀ {V : Type u} [Finite V] {G : SimpleGraph V},
  PlaneDrawing G → G.edgeSet → G.edgeSet → Point → Prop
def TransverseAtValue : TransverseAtType.{u} := fun {_} [_] {_} D e f x =>
  ∃ a b c d : Point, segment ℝ a b ⊆ D.edge e ∧ segment ℝ c d ⊆ D.edge f ∧
    x ∈ openSegment ℝ a b ∧ x ∈ openSegment ℝ c d ∧
    (b.1 - a.1) * (d.2 - c.2) ≠ (b.2 - a.2) * (d.1 - c.1)

def GoodType := ∀ {V : Type u} [Finite V] {G : SimpleGraph V}, PlaneDrawing G → Prop
def GoodValue : GoodType.{u} := fun {V} [_] {G} D =>
  (∀ (e : G.edgeSet) (v : V), D.point v ∉ D.edgeInterior e) ∧
  ∀ e f : G.edgeSet, e ≠ f → ∀ x ∈ D.edgeInterior e ∩ D.edgeInterior f,
    (∀ v : V, v ∈ e.val → v ∉ f.val) ∧ D.TransverseAt e f x ∧
    ∀ g : G.edgeSet, x ∈ D.edgeInterior g → g = e ∨ g = f

def crossingsType := ∀ {V : Type u} [Finite V] {G : SimpleGraph V}, PlaneDrawing G → Set Point
def crossingsValue : crossingsType.{u} := fun {_} [_] {G} D =>
  {x | ∃ e f : G.edgeSet, e ≠ f ∧ x ∈ D.edgeInterior e ∩ D.edgeInterior f}

def crossingCountType := ∀ {V : Type u} [Finite V] {G : SimpleGraph V}, PlaneDrawing G → ℕ
def crossingCountValue : crossingCountType.{u} := fun {_} [_] {_} D => D.crossings.ncard

end GDrawingSpec
end A056
