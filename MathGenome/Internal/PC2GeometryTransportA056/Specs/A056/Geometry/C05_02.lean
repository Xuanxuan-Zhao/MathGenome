import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GLatticeCell

open MeasureTheory
namespace A056.GLattice.Spec

def blichfeldt : Prop :=
  ∀ {n : ℕ} [NeZero n] (B : E n ≃ₗ[ℝ] E n) {A : Set (E n)},
    NullMeasurableSet A (euclideanVolume n) → covolume B < euclideanVolume n A →
      ∃ x ∈ A, ∃ y ∈ A, x ≠ y ∧ x - y ∈ lattice B

end A056.GLattice.Spec
