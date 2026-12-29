import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GCellTiling
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GFacets

open scoped RealInnerProductSpace
namespace A056.Geometry.GCellEdgesSpec
open GLattice

def edge_vector : Prop := ∀ (B : E 2 ≃ₗ[ℝ] E 2) (F : Set (E 2)),
  IsEdge (voronoiCell (lattice B)) F →
  ∃ v ∈ lattice B, v ≠ 0 ∧
    F = {x ∈ voronoiCell (lattice B) | ⟪v, x⟫ = ‖v‖ ^ 2 / 2} ∧
    (∃ x ∈ intrinsicInterior ℝ F, ⟪v, x⟫ = ‖v‖ ^ 2 / 2 ∧
      ∀ w ∈ lattice B, w ≠ 0 → w ≠ v → ⟪w, x⟫ < ‖w‖ ^ 2 / 2) ∧
    (¬ ∃ z ∈ lattice B, v = z + z) ∧
    ∀ w ∈ lattice B, (∃ z ∈ lattice B, v - w = z + z) →
      w ≠ v → w ≠ -v → ‖v‖ < ‖w‖

def six_edges : Prop := ∀ B : E 2 ≃ₗ[ℝ] E 2,
  {F | IsEdge (voronoiCell (lattice B)) F}.Finite ∧
  {F | IsEdge (voronoiCell (lattice B)) F}.ncard ≤ 6

end A056.Geometry.GCellEdgesSpec
