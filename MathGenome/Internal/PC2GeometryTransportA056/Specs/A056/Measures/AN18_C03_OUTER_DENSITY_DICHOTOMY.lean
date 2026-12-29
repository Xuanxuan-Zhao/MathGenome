import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.HausdorffData
import Mathlib.MeasureTheory.Measure.NullMeasurable

open MeasureTheory Metric Filter Set
open scoped ENNReal Topology

namespace A056.OuterDensitySpec

def dichotomy : Prop :=
  ∀ (m : ℕ) (τ : OuterMeasure (sphere (0 : E (m+1)) 1)) (F : Set (E (m+1))),
    F ⊆ sphere 0 1 →
    NullMeasurableSet F ((H m).restrict (sphere 0 1)) →
    τ (Subtype.val ⁻¹' F) = 0 →
    ∀ᵐ e ∂(H m).restrict (sphere (0 : E (m+1)) 1), e ∈ F →
      limsup (fun t : ℝ => τ (Subtype.val ⁻¹' ball e t) / ENNReal.ofReal t ^ m)
        (𝓝[>] 0) ∈ ({0, ∞} : Set ℝ≥0∞)

end A056.OuterDensitySpec
