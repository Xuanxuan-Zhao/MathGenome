import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.OrientedData
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.AN18_C05_CURRENTS
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.AN18_C03_FLAT_BLOWUP

open MeasureTheory Filter TopologicalSpace
open scoped ENNReal Topology

namespace A056.OrientedCycleTangentSpec

/-- The ambient measure is the pushforward from the whole-space open subtype.
The scalar derivative of the dilation contributes the factor r^(-m) on forms. -/
def tangent : Prop :=
  ∀ {n m : ℕ}, 1 ≤ m → m ≤ n →
    ∀ (T : Current (⊤ : Opens (E n)) m), IsNormalCurrent T →
    IsCompact (currentSupport T) → currentBoundary T = 0 →
    ∀ (hf : HasLocallyFiniteMass T) (M : Set (E n)) (h : E n → ℝ),
    NullMeasurableSet M (H m) → CountablyRectifiable m M →
    SigmaFinite ((H m).restrict M) → AEMeasurable h ((H m).restrict M) →
    (∀ᵐ x ∂(H m).restrict M, 0 < h x) →
    let μ := (currentMeasure T hf).map Subtype.val
    μ = ((H m).restrict M).withDensity (fun y => ENNReal.ofReal (h y)) →
    IsRealRectifiable T ∧
    ∃ (P : E n → G n m) (ξ : E n → ExteriorVector n m),
      HasChartTangents M P ∧ RepresentsCurrent T μ ξ ∧
      ∀ᵐ x ∂μ,
        let σ := ENNReal.ofReal (h x) • (H m).restrict (planeSubspace (P x) : Set (E n))
        massNorm (m := m) (ξ x) = 1 ∧ OrientsPlane (m := m) (ξ x) (P x) ∧
        tendstoOnCompactTests (blowUp m μ x) (𝓝[>] 0) σ ∧
        ∀ α : TestForm (⊤ : Opens (E n)) m,
          Tendsto (fun r : ℝ => (r ^ m)⁻¹ * ∫ y, ξ y (α (η x r y)) ∂μ)
            (𝓝[>] 0) (𝓝 (∫ z, ξ x (α z) ∂σ))

end A056.OrientedCycleTangentSpec
