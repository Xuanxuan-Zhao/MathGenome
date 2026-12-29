import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GFacets
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GBodies
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.HausdorffData

open MeasureTheory Filter Topology
open scoped ENNReal
namespace A056.Geometry.GBoundaryAreaSpec

def polytope_boundary_area : Prop :=
  ∀ {n : ℕ}, 2 ≤ n → ∀ K : ConvexBody (E n), IsPolytope (K : Set (E n)) →
    (interior (K : Set (E n))).Nonempty →
    {F | IsFacet (K : Set (E n)) F}.Finite ∧
    ∀ x : {F // IsFacet (K : Set (E n)) F} → E n, (∀ F, x F ∈ F.val) →
      H (↑(n - 1) : ℝ) (frontier (K : Set (E n))) =
        ∑' F : {F // IsFacet (K : Set (E n)) F}, volume {v : affineDirection F.val | x F + v.val ∈ F.val}

def boundary_area_mono : Prop :=
  ∀ {n : ℕ}, 2 ≤ n → ∀ K L : ConvexBody (E n),
    (interior (K : Set (E n))).Nonempty → (interior (L : Set (E n))).Nonempty → K ≤ L →
    H (↑(n - 1) : ℝ) (frontier (K : Set (E n))) ≤ H (↑(n - 1) : ℝ) (frontier (L : Set (E n)))

def boundary_area_lt_top : Prop :=
  ∀ {n : ℕ}, 2 ≤ n → ∀ K : ConvexBody (E n), (interior (K : Set (E n))).Nonempty →
    H (↑(n - 1) : ℝ) (frontier (K : Set (E n))) < ∞

def continuousAt_boundary_area : Prop :=
  ∀ {n : ℕ}, 2 ≤ n → ∀ K : ConvexBody (E n), (interior (K : Set (E n))).Nonempty →
    ContinuousAt (fun L : ConvexBody (E n) => H (↑(n - 1) : ℝ) (frontier (L : Set (E n)))) K

end A056.Geometry.GBoundaryAreaSpec
