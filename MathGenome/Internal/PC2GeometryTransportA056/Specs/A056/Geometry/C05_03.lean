import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GLatticeData

open MeasureTheory
open scoped Pointwise
namespace A056.GLattice.Spec

def minkowski_first : Prop :=
  ∀ {n : ℕ}, 1 ≤ n → ∀ (B : E n ≃ₗ[ℝ] E n) {K : Set (E n)},
    NullMeasurableSet K (euclideanVolume n) → Convex ℝ K → K = -K →
    2 ^ n * covolume B < euclideanVolume n K →
    ∃ x ∈ lattice B, x ≠ 0 ∧ x ∈ K

def minkowski_first_compact : Prop :=
  ∀ {n : ℕ}, 1 ≤ n → ∀ (B : E n ≃ₗ[ℝ] E n) {K : Set (E n)},
    IsCompact K → Convex ℝ K → K = -K →
    2 ^ n * covolume B ≤ euclideanVolume n K →
    ∃ x ∈ lattice B, x ≠ 0 ∧ x ∈ K

end A056.GLattice.Spec
