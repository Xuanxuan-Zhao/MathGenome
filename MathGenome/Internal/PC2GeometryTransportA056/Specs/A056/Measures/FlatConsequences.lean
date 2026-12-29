import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.PlaneData
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.DensityData

open MeasureTheory Metric Filter
open scoped ENNReal Topology
namespace A056.FlatConsequencesSpec

def flatConsequences : Prop :=
  ∀ {n m : ℕ}, 1 ≤ m → m ≤ n →
  ∀ (μ : Measure (E n)) [IsLocallyFiniteMeasure μ] (x : E n) (P : G n m)
    (c : ℝ≥0∞), 0 < c → c < ∞ →
    tendstoOnCompactTests (blowUp m μ x) (𝓝[>] 0)
      (c • (H m).restrict (planeSubspace P : Set (E n))) →
    hasDensity m μ x c ∧
    (∀ a : ℝ, 0 < a →
      Tendsto (fun r => (ENNReal.ofReal r ^ m)⁻¹ * μ (ball x r \ X x P a))
        (𝓝[>] 0) (𝓝 0)) ∧
    ∀ Q : G n m, (∀ a : ℝ, 0 < a → a < 1 →
      Tendsto (fun r => (ENNReal.ofReal r ^ m)⁻¹ * μ (ball x r \ X x Q a))
        (𝓝[>] 0) (𝓝 0)) → Q = P

end A056.FlatConsequencesSpec
