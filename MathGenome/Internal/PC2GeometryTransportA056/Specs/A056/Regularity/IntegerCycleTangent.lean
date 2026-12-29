import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.IntegralLimitData
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.SmoothPush
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.DensityData

open MeasureTheory Filter TopologicalSpace
open scoped Topology ENNReal
namespace A056.IntegerCycleTangentSpec

/-- The frame i parametrizes the oriented plane. Its pushforward of volume
is normalized Hausdorff measure on that plane. The current is tested by
the smooth dilation pullback with any fixed cutoff equal to one near its
compact support. -/
def integer : Prop :=
  ∀ {N m : ℕ} {S : ℕ → AmbientCurrent N m} {T : AmbientCurrent N m},
    CycleLimitData S T → 1 ≤ m → ∀ (ht : HasLocallyFiniteMass T)
      (x : E N) (i : E m →ₗᵢ[ℝ] E N) (h : ℝ), 0 < h →
    tendstoOnCompactTests
      (blowUp m ((currentMeasure T ht).map Subtype.val) x) (𝓝[>] 0)
      (ENNReal.ofReal h • volume.map i) →
    (∀ χ, IsPushCutoff T (η x 1) χ → ∀ α : AmbientTest N m,
      Tendsto (fun r => smoothPushPairing T (η x r) χ α) (𝓝[>] 0)
        (𝓝 (h * ∫ y : E m, standardOrientation m
          (exteriorPullback i.toContinuousLinearMap m (α (i y)))))) →
    ∃ z : ℤ, h = (z : ℝ)

end A056.IntegerCycleTangentSpec
