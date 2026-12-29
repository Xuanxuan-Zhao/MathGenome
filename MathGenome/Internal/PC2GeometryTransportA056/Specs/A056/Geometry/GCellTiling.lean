import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GVoronoi
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GPolyData

open MeasureTheory
namespace A056.Geometry.GCellTilingSpec
open GLattice

def shape : Prop := ∀ {n : ℕ} (B : E n ≃ₗ[ℝ] E n),
  let V := voronoiCell (lattice B)
  IsPolytope V ∧ IsCompact V ∧ Convex ℝ V ∧ (0 : E n) ∈ interior V

def nearest : Prop := ∀ {n : ℕ} (B : E n ≃ₗ[ℝ] E n) (x : E n),
  ∃ v : lattice B, ∀ w : lattice B, ‖x - v.val‖ ≤ ‖x - w.val‖

def tiling : Prop := ∀ {n : ℕ} (B : E n ≃ₗ[ℝ] E n),
  let T := fun v : lattice B => {x : E n | x - v.val ∈ voronoiCell (lattice B)}
  (⋃ v, T v) = Set.univ ∧
  (Pairwise fun v w => Disjoint (interior (T v)) (interior (T w))) ∧
  ∀ v w, v ≠ w → T v ∩ T w ⊆ {x | ‖x - v.val‖ = ‖x - w.val‖} ∧
    euclideanVolume n (T v ∩ T w) = 0

def fundamental : Prop := ∀ {n : ℕ} (B : E n ≃ₗ[ℝ] E n),
  IsAddFundamentalDomain (lattice B).toAddSubgroup (voronoiCell (lattice B)) (euclideanVolume n)

def volume_eq : Prop := ∀ {n : ℕ} (B : E n ≃ₗ[ℝ] E n),
  euclideanVolume n (voronoiCell (lattice B)) = covolume B

end A056.Geometry.GCellTilingSpec
