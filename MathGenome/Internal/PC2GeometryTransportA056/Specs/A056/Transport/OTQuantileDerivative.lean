import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTQuantile
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.MeasureTheory.Measure.WithDensity

open MeasureTheory
open scoped ENNReal

namespace A056.Transport.QuantileDerivativeSpec

/-- Applies in particular to the ambient law of an interval probability
with its density extended by zero. -/
def quantile_derivative : Prop :=
  ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ] (p : ℝ → ℝ≥0∞),
    AEMeasurable p volume → volume.withDensity p = μ →
    ∀ᵐ s ∂uniform01, DifferentiableAt ℝ (quantile μ) s ∧
      (p (quantile μ s)).toReal * deriv (quantile μ) s = 1

end A056.Transport.QuantileDerivativeSpec
