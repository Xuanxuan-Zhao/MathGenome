import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.IntegralLimitData
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.CurrentMeasure

open MeasureTheory TopologicalSpace Metric Filter
open scoped ENNReal Topology
namespace A056.CycleDensity

def boundSpec : Prop :=
  ∀ (N : ℕ) (m : ℤ), 0 < m → ∃ b : ℝ, 0 < b ∧
    (ClosureInDegree N (m - 1) →
    ∀ (S : ℕ → Current (⊤ : Opens (E N)) m) (T : Current (⊤ : Opens (E N)) m),
    CycleLimitData S T → ∀ h : HasLocallyFiniteMass T,
    let μ := (currentMeasure T h).map Subtype.val
    let D := fun x : E N => limsup (fun r : ℝ =>
      μ (ball x r) / (ENNReal.ofReal r) ^ m.toNat) (𝓝[>] 0)
    Measurable D ∧ ∀ᵐ x ∂μ, ENNReal.ofReal b ≤ D x)

end A056.CycleDensity
