import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GComplexData
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

noncomputable section
open scoped RealInnerProductSpace
namespace A056.Geometry.Delaunay

/-- D03.05 site hypotheses. No restriction on cocircular sites. -/
def Admissible (P : Set (E 2)) : Prop :=
  P.Finite ∧ ¬ Collinear ℝ P ∧
    ∀ p ∈ P, ∀ q ∈ P, ∀ r ∈ P, p ≠ q → p ≠ r → q ≠ r →
      ¬ Collinear ℝ ({p, q, r} : Set (E 2))

def cell (P : Set (E 2)) (p : E 2) : Set (E 2) :=
  {x | ∀ q ∈ P, ‖x - p‖ ≤ ‖x - q‖}

def nearestSites (P : Set (E 2)) (x : E 2) : Set (E 2) :=
  {p ∈ P | x ∈ cell P p}

def voronoiVertices (P : Set (E 2)) : Set (E 2) :=
  {x | ∃ p ∈ P, x ∈ (cell P p).extremePoints ℝ}

/-- A nondegenerate segment witnesses positive length, including for rays. -/
def DualEdge (P : Set (E 2)) (p q : E 2) : Prop :=
  p ∈ P ∧ q ∈ P ∧ p ≠ q ∧
    ∃ x y : E 2, x ≠ y ∧ segment ℝ x y ⊆ cell P p ∩ cell P q

abbrev LiftSpace := WithLp 2 (E 2 × ℝ)

def liftSite (p : E 2) : LiftSpace :=
  WithLp.toLp 2 (p, ‖p‖ ^ 2)

def liftedHull (P : Set (E 2)) : Set LiftSpace :=
  convexHull ℝ (liftSite '' P)

def planeHeight (x : E 2) (b : ℝ) (y : E 2) : ℝ :=
  2 * ⟪x, y⟫ + b

def contact (P : Set (E 2)) (x : E 2) (b : ℝ) : Set LiftSpace :=
  {u ∈ liftedHull P | u.snd = planeHeight x b u.fst}

/-- The entire hull may be in contact with the plane. -/
def LowerFace (P : Set (E 2)) (F : Set LiftSpace) : Prop :=
  F.Nonempty ∧ ∃ (x : E 2) (b : ℝ),
    (∀ u ∈ liftedHull P, planeHeight x b u.fst ≤ u.snd) ∧ F = contact P x b

/-- All nonempty subfaces, including each supporting contact face itself. -/
def subdivision (P : Set (E 2)) : Set (Set (E 2)) :=
  {S | ∃ F G : Set LiftSpace, LowerFace P F ∧ IsFace F G ∧ G.Nonempty ∧
    S = (fun u : LiftSpace => u.fst) '' G}

end A056.Geometry.Delaunay

namespace A056.Geometry.GDelaunayDataSpec
open Delaunay

def AdmissibleType := Set (E 2) → Prop
def cellType := Set (E 2) → E 2 → Set (E 2)
def nearestSitesType := Set (E 2) → E 2 → Set (E 2)
def voronoiVerticesType := Set (E 2) → Set (E 2)
def DualEdgeType := Set (E 2) → E 2 → E 2 → Prop
def LiftSpaceType := Type
def liftSiteType := E 2 → LiftSpace
def liftedHullType := Set (E 2) → Set LiftSpace
def planeHeightType := E 2 → ℝ → E 2 → ℝ
def contactType := Set (E 2) → E 2 → ℝ → Set LiftSpace
def LowerFaceType := Set (E 2) → Set LiftSpace → Prop
def subdivisionType := Set (E 2) → Set (Set (E 2))

end A056.Geometry.GDelaunayDataSpec
