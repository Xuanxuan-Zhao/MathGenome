import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GCellTiling

namespace A056.Geometry.GCellRadiiSpec
open GLattice

def packing_iff : Prop := ∀ {n : ℕ} [NeZero n] (B : E n ≃ₗ[ℝ] E n) (r : ℝ), 0 ≤ r →
  (ballPacking (lattice B) r ↔ r ≤ euclideanMinimum (lattice B) 0 / 2)

def covering_iff : Prop := ∀ {n : ℕ} (B : E n ≃ₗ[ℝ] E n) (r : ℝ), 0 ≤ r →
  (ballCovering (lattice B) r ↔ coveringRadius (lattice B) ≤ r)

def radius_eq : Prop := ∀ {n : ℕ} (B : E n ≃ₗ[ℝ] E n),
  IsGreatest ((fun x => ‖x‖) '' voronoiCell (lattice B)) (coveringRadius (lattice B)) ∧
  coveringRadius (lattice B) = ⨆ x : E n, Metric.infDist x (lattice B : Set (E n))

def bounds : Prop := ∀ {n : ℕ} [NeZero n] (B : E n ≃ₗ[ℝ] E n),
  euclideanMinimum (lattice B) (Fin.rev 0) / 2 ≤ coveringRadius (lattice B) ∧
  coveringRadius (lattice B) ≤ (∑ i, euclideanMinimum (lattice B) i) / 2

end A056.Geometry.GCellRadiiSpec
