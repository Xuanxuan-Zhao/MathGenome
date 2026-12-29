import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTIntervalGeodesic
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTQuantileDerivative

open MeasureTheory Set
open scoped ENNReal
namespace A056.Transport.IntervalSpec

/-- The first conjunct includes the interval infimum formula, squared W₂ integral,
uniqueness and pointwise canonical interpolation. Densities are taken on the
real line for the inclusion pushforward, i.e. extended by zero off the interval. -/
def compactIntervalQuantiles : Prop :=
  intervalGeodesic ∧
  ∀ {a b : ℝ}, a ≤ b → ∀ (μ ν : Laws a b) (γ : ↥(Icc (0 : ℝ) 1) → Laws a b),
    Geodesic μ ν γ →
    intervalLaw μ.law.toMeasure ≪ volume →
    intervalLaw ν.law.toMeasure ≪ volume →
    ∀ t, let ρ := intervalLaw (γ t).law.toMeasure
         (∃ p : ℝ → ℝ≥0∞, Measurable p ∧ volume.withDensity p = ρ) ∧
         ∀ p : ℝ → ℝ≥0∞, AEMeasurable p volume → volume.withDensity p = ρ →
           ∀ᵐ s ∂uniform01, DifferentiableAt ℝ (Q (γ t)) s ∧
             (p (Q (γ t) s)).toReal * deriv (Q (γ t)) s = 1

end A056.Transport.IntervalSpec
