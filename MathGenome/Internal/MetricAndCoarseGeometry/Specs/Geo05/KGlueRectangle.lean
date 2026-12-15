import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.KSeam
import Mathlib.Analysis.InnerProductSpace.PiL2

open Metric Set

namespace Geo05.Specs

abbrev RectanglePlane := EuclideanSpace ℝ (Fin 2)

/-- Closed coordinate box in the Euclidean plane, with the restricted Euclidean metric. -/
def rectangleBox (l a b : ℝ) : Set RectanglePlane :=
  {p | p 0 ∈ Icc 0 l ∧ p 1 ∈ Icc a b}

abbrev EuclideanSquare (l : ℝ) := rectangleBox l 0 l

/-- The four edges, specified by the fixed coordinate and its lower or upper endpoint. -/
def squareEdge (l : ℝ) (i : Fin 2) (upper : Bool) : Set (EuclideanSquare l) :=
  {p | p.val i = if upper then l else 0}

/-- Gluing two squares along arbitrary whole edges gives the closed rectangle
    ([0,l] × [-l,l]), whose side lengths are (l) and (2l). -/
def glueRectangle : Prop :=
  ∀ {X Y : Type*} [MetricSpace X] [MetricSpace Y] (l : ℝ), 0 < l →
    ∀ (cx : X ≃ᵢ EuclideanSquare l) (cy : Y ≃ᵢ EuclideanSquare l)
      (i j : Fin 2) (u v : Bool)
      (e : squareEdge l i u ≃ᵢ squareEdge l j v),
      ∃ _ : Nonempty (squareEdge l i u),
        let f : squareEdge l i u → X := fun p => cx.symm p.val
        let g : squareEdge l i u → Y := fun p => cy.symm (e p).val
        let hf : Isometry f := cx.symm.isometry.comp isometry_subtype_coe
        let hg : Isometry g := cy.symm.isometry.comp (isometry_subtype_coe.comp e.isometry)
        Nonempty (GlueSpace hf hg ≃ᵢ rectangleBox l (-l) l)

end Geo05.Specs
