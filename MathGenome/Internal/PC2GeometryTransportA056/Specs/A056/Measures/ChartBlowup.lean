import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.GraphAtlas
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.JacobianData
import Mathlib.MeasureTheory.Function.LocallyIntegrable

open MeasureTheory Filter Set
open scoped NNReal Topology

namespace A056.ChartBlowupSpec

def chartBlowup : Prop :=
  ∀ {m n : ℕ}, 1 ≤ m → m ≤ n →
  ∀ {K A : Set (E m)} {f : E m → E n} {L B : ℝ≥0},
    IsCompact K → LipschitzWith L f →
    (∀ x ∈ K, DifferentiableAt ℝ f x ∧ Function.Injective (fderiv ℝ f x)) →
    (∀ x ∈ K, ∀ y ∈ K, dist x y ≤ B * dist (f x) (f y)) →
    A ⊆ K → NullMeasurableSet (f '' A) (H m) →
    ∀ {w : E n → ℝ}, LocallyIntegrable w ((H m).restrict (f '' A)) →
    NullMeasurableSet A (euclideanVolume m) ∧
    ∀ᵐ x ∂(H m).restrict (f '' A), ∃ a ∈ A, f a = x ∧
      ∀ φ : E n → ℝ, Continuous φ → HasCompactSupport φ →
        Tendsto (fun r : ℝ => (r ^ m)⁻¹ *
          ∫ y in f '' A, φ (r⁻¹ • (y - x)) * w y ∂H m)
          (𝓝[>] 0) (𝓝 (w x * ∫ y in Set.range (fderiv ℝ f a), φ y ∂H m))

end A056.ChartBlowupSpec
