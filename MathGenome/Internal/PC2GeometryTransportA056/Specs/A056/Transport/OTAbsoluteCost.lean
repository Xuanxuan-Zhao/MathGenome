import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTQuantile
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTWpData

open MeasureTheory A056.OT
namespace A056.Transport.AbsoluteCostSpec

def lower : Prop :=
  ∀ {μ ν : ProbabilityMeasure ℝ}, HasFiniteMoment 1 μ → HasFiniteMoment 1 ν →
    ∀ {π : ProbabilityMeasure (ℝ × ℝ)}, π ∈ couplings μ ν →
      (∫ t, |cdf μ t - cdf ν t|) ≤ ∫ z, |z.1 - z.2| ∂(π : Measure (ℝ × ℝ))

def attained : Prop :=
  ∀ {μ ν : ProbabilityMeasure ℝ}, HasFiniteMoment 1 μ → HasFiniteMoment 1 ν →
    Integrable (fun t => |cdf μ t - cdf ν t|) volume ∧
    (∫ z, |z.1 - z.2| ∂(uniform01.map (fun u => (quantile μ u, quantile ν u)))) =
      ∫ t, |cdf μ t - cdf ν t|

end A056.Transport.AbsoluteCostSpec
