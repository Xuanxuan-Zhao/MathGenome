import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.AN18_C06_PROJECTION_NULL
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

open MeasureTheory Filter Metric
open scoped ENNReal Topology

namespace A056.RectifiableCycleWeightSpec

def fineBound : Prop :=
  ∀ {N m : ℕ}, 1 ≤ m → ∀ (μ : Measure (E N)) [IsFiniteMeasure μ] (b : ℝ), 0 < b →
    ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ S : Set (E N),
      (∀ x ∈ S, ENNReal.ofReal b ≤ limsup
        (fun r : ℝ => μ (ball x r) / ENNReal.ofReal r ^ m) (𝓝[>] 0)) →
      H m S ≤ C ∧ ∀ δ : ℝ≥0∞, 0 < δ → HContent m δ S ≤ C

def weight : Prop :=
  ∀ {N m : ℕ}, 1 ≤ m → ∀ (T : AmbientCurrent N m), CompactNormal T →
    ∀ (hl : HasLocallyFiniteMass T) (b : ℝ), 0 < b →
    let μ : Measure (E N) := (currentMeasure T hl).map Subtype.val
    (∀ᵐ x ∂μ, ENNReal.ofReal b ≤ limsup
      (fun r : ℝ => μ (ball x r) / ENNReal.ofReal r ^ m) (𝓝[>] 0)) →
    ∃ (M : Set (E N)) (h : E N → ℝ≥0∞), MeasurableSet M ∧ CountablyRectifiable m M ∧
      H m M < ∞ ∧ SigmaFinite ((H m).restrict M) ∧ Measurable h ∧
      (∀ᵐ x ∂(H m).restrict M, 0 < h x ∧ h x < ∞) ∧
      μ = ((H m).restrict M).withDensity h

end A056.RectifiableCycleWeightSpec
