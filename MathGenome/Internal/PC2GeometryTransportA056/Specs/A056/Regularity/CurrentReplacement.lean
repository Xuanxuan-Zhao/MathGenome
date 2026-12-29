import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.CurrentMaps
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.CurrentMeasure

open MeasureTheory Metric
open scoped ENNReal
namespace A056.CurrentReplacementSpec

def null : Prop :=
  ∀ {N : ℕ} {m : ℤ} {T : AmbientCurrent N m}, 1 ≤ m → CompactNormal T →
    currentBoundary T = 0 → ∀ hT : HasLocallyFiniteMass T,
    let μ := (currentMeasure T hT).map Subtype.val
    ∀ A : Set (E N), MeasurableSet A →
      (∀ x ∈ A, ∀ δ : ℝ, 0 < δ → ∃ r : ℝ, 0 < r ∧ r < δ ∧ μ (sphere x r) = 0 ∧
        ∃ S : AmbientCurrent N m, IsNormalCurrent S ∧ currentSupport S ⊆ closedBall x r ∧
          currentBoundary S = currentBoundary (restrictCurrent T hT (ball x r) measurableSet_ball) ∧
          currentMass S ≤ μ (ball x r) / 2) →
      μ A = 0

end A056.CurrentReplacementSpec
